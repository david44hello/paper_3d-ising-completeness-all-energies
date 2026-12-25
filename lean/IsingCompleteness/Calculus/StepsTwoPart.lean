-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoRow

/-!
# Two cuttings: parts and readings of one vector

`tw_part`: the adjoint of a product map, applied to `F(H) f` with a localized `f`, is close to a vector of the same form. `tw_adj_nonsurj`, `tw_part_occ`: product maps respect the vacuum of the factors up to small errors. `tw_read`: readings of localized vectors.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

/-! ### Heat operators and the vacuum -/

section heat
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {κ : Type} [Fintype κ]

theorem K_heat_symm (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (t : κ → ℝ) (f g : S.KK ω κ) : ⟪S.Kheat ω t f, g⟫_ℂ = ⟪f, S.Kheat ω t g⟫_ℂ := by
  obtain ⟨k₀, h⟩ := row_facts T hIn.lattice
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  obtain ⟨y, hy, rfl⟩ := Ultra.exists_mk hω g
  have bH := opBdd_heat S (ι := κ) fun k i => ⌈t i * S.R k⌉₊
  unfold ScalingSequence.Kheat
  rw [Ultra.map_mk _ bH x hx, Ultra.map_mk _ bH y hy]
  refine tendsto_nhds_unique ((Ultra.inner_mk _ _ (bH.apply hx) hy).congr' ?_) (Ultra.inner_mk _ _ hx (bH.apply hy))
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
  have h1 := ContinuousLinearMap.isSelfAdjoint_iff'.1 ((h k hk κ).heat_pos fun i => ⌈t i * S.R k⌉₊).isSelfAdjoint
  conv_lhs => rw [← h1, ContinuousLinearMap.adjoint_inner_left]

theorem K_heat_zero (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (B : Set (κ × Plane)) (f : S.KK ω κ) : S.Kheat ω (fun _ => 0) (S.KE ω B f) = S.KE ω B f := by
  obtain ⟨k₀, h⟩ := row_facts T hIn.lattice
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  have bH := opBdd_heat S (ι := κ) fun k _ => ⌈0 * (S.R k : ℝ)⌉₊
  have bE := opBdd_EB S (ι := κ) B
  unfold ScalingSequence.Kheat ScalingSequence.KE
  rw [Ultra.map_mk _ bE x hx, Ultra.map_mk _ bH _ (bE.apply hx)]
  refine mk_eq_of_ev (bH.apply (bE.apply hx)) (bE.apply hx) ?_
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
  have e : (fun _ : κ => ⌈0 * (S.R k : ℝ)⌉₊) = fun _ => 0 := by funext i; rw [zero_mul, Nat.ceil_zero]
  rw [e, (h k hk κ).heat_zero]
  exact congrArg (fun A : S.L2 κ k →L[ℂ] S.L2 κ k => A (x k)) (EB_comp_of_subset S k B Set.univ (Set.subset_univ _)).2

/-- A long time in one factor makes an occupied vector small. -/
theorem tw_heat_occ {z : T.HH κ} (hz : T.Occupied z) {t : κ → ℝ} (ht : ∀ i, 0 ≤ t i) {j : κ} {n : ℕ} (hj : t j = n) : ‖T.heatH t z‖ ≤ Real.exp (-T.m) ^ n * ‖z‖ := by
  classical
  have e : T.heatH t z = HT.map (fun i => (T.heat (t i)).comp (offVac T)) z := by
    conv_lhs => rw [← show T.occ z = z from hz]
    change ((HT.map fun i => T.heat (t i)).comp (T.occ : T.HH κ →L[ℂ] T.HH κ)) z = _
    rw [occ_eq, HT.map_comp]
  rw [e]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (HT.norm_map_le _) z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h0 : ∀ i, ‖(T.heat (t i)).comp (offVac T)‖ ≤ if i = j then Real.exp (-T.m) ^ n else 1 := fun i => by
    split_ifs with h
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
      rw [h, hj]
      exact (heat_nat_gap n (inner_vac_offVac T ψ)).trans (mul_le_mul_of_nonneg_left (offVac_norm_le T ψ) (by positivity))
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
      rw [one_mul]; exact (norm_heat_le T (ht i) _).trans (offVac_norm_le T ψ)
  refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h0 i).trans (le_of_eq ?_)
  simp

open Classical in
/-- The part of a vector with a vacuum in some factor is a sum of heat operators with a long time in some factors. -/
theorem tw_expand {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : T.HH κ →L[ℂ] X) (y : T.HH κ) {M : ℝ} (hM : 0 ≤ M) {N : ℕ → ℝ} (hN0 : ∀ n, 0 ≤ N n) (hN : Tendsto N atTop (nhds 0))
    (h : ∀ (n : ℕ) (J : Finset κ), J ≠ Finset.univ → ‖R (T.heatH (fun i => if i ∈ J then 0 else (n : ℝ)) y)‖ ≤ M + N n) : ‖R (y - T.occ y)‖ ≤ 2 ^ Fintype.card κ * M := by
  -- the product of `1 - e^{-nH}`
  have h2 : ∀ n : ℕ, ‖R (y - HT.map (fun _ : κ => ContinuousLinearMap.id ℂ T.H - T.heat n) y)‖ ≤ 2 ^ Fintype.card κ * (M + N n) := fun n => by
    have e1 : HT.map (fun _ : κ => ContinuousLinearMap.id ℂ T.H - T.heat n) = ∑ J : Finset κ, HT.map (J.piecewise (fun _ => ContinuousLinearMap.id ℂ T.H) fun _ => -T.heat n) := by
      have h3 := (HT.mapMulti (fun _ : κ => T.H) (fun _ : κ => T.H)).map_add_univ (fun _ => ContinuousLinearMap.id ℂ T.H) fun _ => -T.heat n
      refine Eq.trans ?_ h3
      refine congrArg HT.map (funext fun i => ?_)
      rw [Pi.add_apply, sub_eq_add_neg]
    have e2 : ∀ J : Finset κ, HT.map (J.piecewise (fun _ : κ => ContinuousLinearMap.id ℂ T.H) fun _ => -T.heat n) =
        (∏ i : κ, if i ∈ J then (1 : ℂ) else -1) • T.heatH fun i => if i ∈ J then 0 else (n : ℝ) := fun J => by
      have h3 := (HT.mapMulti (fun _ : κ => T.H) (fun _ : κ => T.H)).map_smul_univ (fun i => if i ∈ J then (1 : ℂ) else -1) fun i => T.heat (if i ∈ J then 0 else (n : ℝ))
      refine Eq.trans (congrArg HT.map (funext fun i => ?_)) h3
      by_cases hi : i ∈ J
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi, ite_eq_left hi, ite_eq_left hi, heat_zero, one_smul]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, ite_eq_right hi, ite_eq_right hi, neg_one_smul]
    have e3 : HT.map ((Finset.univ : Finset κ).piecewise (fun _ : κ => ContinuousLinearMap.id ℂ T.H) fun _ => -T.heat n) y = y := by
      have : (Finset.univ : Finset κ).piecewise (fun _ : κ => ContinuousLinearMap.id ℂ T.H) (fun _ => -T.heat n) = fun _ => ContinuousLinearMap.id ℂ T.H := by
        funext i; exact Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_univ i)
      rw [this, HT.map_id]; rfl
    have e4 : y - HT.map (fun _ : κ => ContinuousLinearMap.id ℂ T.H - T.heat n) y =
        -∑ J ∈ Finset.univ.erase (Finset.univ : Finset κ), HT.map (J.piecewise (fun _ => ContinuousLinearMap.id ℂ T.H) fun _ => -T.heat n) y := by
      rw [e1, _root_.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset κ)), e3]; abel
    rw [e4, map_neg, norm_neg, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun J hJ => (?_ : _ ≤ M + N n)).trans ?_)
    · rw [e2, _root_.smul_apply, map_smul, norm_smul, norm_prod, Finset.prod_eq_one fun i _ => by split_ifs <;> simp, one_mul]
      exact h n J (Finset.ne_of_mem_erase hJ)
    · rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hM (hN0 n))
      have h5 : (Finset.univ.erase (Finset.univ : Finset κ)).card ≤ 2 ^ Fintype.card κ := (Finset.card_erase_le).trans (by rw [Finset.card_univ, Fintype.card_finset])
      exact_mod_cast h5
  -- the limit
  have h3 : Tendsto (fun n : ℕ => HT.map (fun _ : κ => ContinuousLinearMap.id ℂ T.H - T.heat n) y) atTop (nhds (T.occ y)) := by
    rw [occ_eq]
    refine HT.tendsto_map_apply (fun _ (n : ℕ) => ContinuousLinearMap.id ℂ T.H - T.heat n) (fun _ => offVac T) 2 (fun _ n => ?_) (fun _ ψ => heat_tendsto ψ) y
    refine (norm_sub_le _ _).trans ?_
    have h4 : ‖T.heat (n : ℝ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact norm_heat_le T (Nat.cast_nonneg _) ψ
    linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := T.H)]
  have h4 := ((R.continuous.tendsto _).comp (h3.const_sub y)).norm
  have h5 : Tendsto (fun n => 2 ^ Fintype.card κ * (M + N n)) atTop (nhds (2 ^ Fintype.card κ * (M + 0))) := (hN.const_add M).const_mul _
  rw [add_zero] at h5
  exact le_of_tendsto_of_tendsto' h4 h5 h2

theorem tw_exp_tendsto (T : ScalingLimit S) (C : ℝ) : Tendsto (fun n : ℕ => C * Real.exp (-T.m) ^ n) atTop (nhds 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-T.m)).le (Real.exp_lt_one_iff.2 (by linarith [T.m_pos]))).const_mul C
  rwa [mul_zero] at h

end heat

/-! ### The adjoint of a product map -/

section part
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {A₀ L b b' : ℝ} {ν κ : Type} [Fintype ν] [Fintype κ] {β : ν → κ} {B : Set (ν × Plane)}

theorem sub_nbhd {ι : Type} {s : ℝ} (hs : 0 ≤ s) (B : Set (ι × Plane)) : B ⊆ nbhd s B := fun x hx => ⟨x.2, hx, by rw [dist_self]; exact hs⟩

/-- **The adjoint of a product map**, applied to `F(H) f₀` with `f₀` localized on `R`: it is close to a vector `F(H) f₁` with `f₁` localized near `R`. -/
theorem tw_part (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hL : 0 < L) (N : RowF Em A₀ L b β B) {F : ℝ → ℝ} (hF : Cl T.m A₀ L b' F) (hb : b' ≤ b) {R : Set (κ × Plane)} {Q₁ : Set (ν × Plane)} (hR : Cov L (liftReg β R)) (hQ₁ : Q₁ ⊆ B)
    (hgeo : ∀ x ∈ nbhd (L ^ (1 / 3 : ℝ) / 3) B, ∀ y, (β x.1, y) ∈ R → dist x.2 y < stp L → ∀ u, dist x.2 u ≤ stp L → (x.1, u) ∈ Q₁)
    {f₀ : S.KK ω κ} {v : T.HH κ} (hv : Em.emb κ v = funOf F (KH1 S ω κ) f₀) {δ : ℝ} (hδ : ‖f₀ - S.KE ω R f₀‖ ≤ δ) :
    ∃ (ζ : T.HH ν) (f₁ : S.KK ω ν), Em.emb ν ζ = funOf F (KH1 S ω ν) f₁ ∧ S.KE ω Q₁ f₁ = f₁ ∧ ‖f₁‖ ≤ 2 * ‖f₀‖ ∧ EnergiesIn (T.stepH ν) (Set.Iic b') ζ ∧
      ‖ContinuousLinearMap.adjoint (S.Kread ω β B) (Em.emb κ v) - Em.emb ν ζ‖ ≤ 2 * δ + 6 * err L * ‖f₀‖ ∧ tw_tl Em Q₁ ζ ≤ 2 * err L * ‖f₀‖ := by
  have hm := T.m_pos
  have hm4 : 0 < T.m / 4 := by positivity
  have he := (err_pos L).le
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  have hF1 := hF.mono hb
  obtain ⟨⟨Λ, -, -, hG⟩, hF01⟩ := hF
  set e := err L with hedef
  set B' := nbhd (L ^ (1 / 3 : ℝ) / 3) B with hB'
  set B'' := nbhd (L ^ (1 / 3 : ℝ) / 3 / 3) B' with hB''
  have hBB : B ⊆ B' := sub_nbhd (by positivity) B
  have hFn : ∀ x : S.KK ω ν, ‖funOf F (KH1 S ω ν) x‖ ≤ ‖x‖ := funOf_K_norm hIn.lattice hω hF01
  have hF2 := ContinuousLinearMap.isSelfAdjoint_iff'.1 (funOf_isSelfAdjoint F (KH1 S ω ν))
  have hF2' := ContinuousLinearMap.isSelfAdjoint_iff'.1 (funOf_isSelfAdjoint F (KH1 S ω κ))
  let Q : Set (ν × Plane) := {x | x ∈ B' ∧ ∃ y, (β x.1, y) ∈ R ∧ dist x.2 y < stp L}
  have hQB' : Q ⊆ B' := fun x hx => hx.1
  have hQQ : nbhd (stp L) Q ⊆ Q₁ := by
    rintro x ⟨u, ⟨h1, y, h2, h3⟩, h4⟩
    exact hgeo (x.1, u) h1 y h2 h3 x.2 (by rw [dist_comm]; exact h4)
  have hQQ₁ : Q ⊆ Q₁ := (sub_nbhd hs0 Q).trans hQQ
  have hQB : Q ⊆ B := hQQ₁.trans hQ₁
  have n' := N.read'.norm
  have n'' := N.norm''
  set g := ContinuousLinearMap.adjoint (S.Kread ω β B') f₀ with hg
  have hgn : ‖g‖ ≤ 2 * ‖f₀‖ := adjoint_norm_le (by norm_num) n' f₀
  set h := ContinuousLinearMap.adjoint (S.Kread ω β B'') f₀ with hh
  have hhn : ‖h‖ ≤ 2 * ‖f₀‖ := adjoint_norm_le (by norm_num) n'' f₀
  -- the identities for adjoints
  have a2 : ‖ContinuousLinearMap.adjoint (S.Kread ω β B') (S.KE ω R f₀) - S.KE ω B' (S.KE ω (liftReg β R) h)‖ ≤ e * ‖f₀‖ := by
    have h1 := adjoint_norm_le (A := (S.KE ω R).comp (S.Kread ω β B') - (S.Kread ω β B'').comp ((S.KE ω (liftReg β R)).comp (S.KE ω B'))) he (N.read'.reg R) f₀
    rwa [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, KE_adj, KE_adj, KE_adj] at h1
  have a3 : ‖ContinuousLinearMap.adjoint (S.Kread ω β B) (funOf F (KH1 S ω κ) f₀) - S.KE ω B (funOf F (KH1 S ω ν) g)‖ ≤ e * ‖f₀‖ := by
    have h1 := adjoint_norm_le (A := (funOf F (KH1 S ω κ)).comp (S.Kread ω β B) - (S.Kread ω β B').comp ((funOf F (KH1 S ω ν)).comp (S.KE ω B))) he (N.energy F hF1) f₀
    rwa [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, KE_adj, hF2, hF2'] at h1
  have hcut := N.cut R hR Q hQB' fun x hx hxQ y hy => by
    by_contra hlt
    exact hxQ ⟨hx, y, hy, not_le.1 hlt⟩
  -- `g` lives on `Q`
  have a4 : ‖g - S.KE ω Q g‖ ≤ 2 * δ + 3 * e * ‖f₀‖ := by
    set k := S.KE ω Q (S.KE ω (liftReg β R) h) with hk
    have h1 : ‖g - k‖ ≤ 2 * δ + 3 * e * ‖f₀‖ := by
      have e1 : g - k = ContinuousLinearMap.adjoint (S.Kread ω β B') (f₀ - S.KE ω R f₀) + (ContinuousLinearMap.adjoint (S.Kread ω β B') (S.KE ω R f₀) - S.KE ω B' (S.KE ω (liftReg β R) h)) + (S.KE ω B' (S.KE ω (liftReg β R) h) - k) := by
        rw [map_sub, ← hg]; abel
      rw [e1]
      have h2 := (adjoint_norm_le (by norm_num) n' (f₀ - S.KE ω R f₀)).trans (mul_le_mul_of_nonneg_left hδ (by norm_num))
      have h3 := (hcut h).trans (mul_le_mul_of_nonneg_left hhn he)
      calc _ ≤ 2 * δ + e * ‖f₀‖ + e * (2 * ‖f₀‖) := (norm_add₃_le).trans (add_le_add (add_le_add h2 a2) h3)
        _ = _ := by ring
    have h4 : g - S.KE ω Q g = (g - k) - S.KE ω Q (g - k) := by
      rw [map_sub, hk, KE_apply S subset_rfl]; abel
    rw [h4]; exact (norm_sub_KE_le S _ _).trans h1
  obtain ⟨ζ, hζ, hζE⟩ := exists_low Em hIn hω hm4 hG (N.bdd.subset (Set.image_mono hQB)) g
  have hsm : tw_tl Em Q₁ ζ ≤ 2 * e * ‖f₀‖ := by
    unfold tw_tl
    rw [hζ]
    refine (norm_sub_KE_mono S hQQ _).trans ((N.loc F hF1 Q hQB g).trans ?_)
    calc e * ‖g‖ ≤ e * (2 * ‖f₀‖) := mul_le_mul_of_nonneg_left hgn he
      _ = _ := by ring
  refine ⟨ζ, S.KE ω Q g, hζ, KE_apply' S hQQ₁ g, (norm_KE_apply_le S _ _).trans hgn, hζE, ?_, hsm⟩
  rw [hv, hζ]
  set w := funOf F (KH1 S ω ν) (S.KE ω Q g) with hw
  have h5 : ContinuousLinearMap.adjoint (S.Kread ω β B) (funOf F (KH1 S ω κ) f₀) - w =
      (ContinuousLinearMap.adjoint (S.Kread ω β B) (funOf F (KH1 S ω κ) f₀) - S.KE ω B (funOf F (KH1 S ω ν) g)) + S.KE ω B (funOf F (KH1 S ω ν) (g - S.KE ω Q g)) - (w - S.KE ω B w) := by
    simp only [map_sub, hw]; abel
  rw [h5]
  have h6 : ‖S.KE ω B (funOf F (KH1 S ω ν) (g - S.KE ω Q g))‖ ≤ 2 * δ + 3 * e * ‖f₀‖ := (norm_KE_apply_le S _ _).trans ((hFn _).trans a4)
  have h7 : ‖w - S.KE ω B w‖ ≤ 2 * e * ‖f₀‖ := by
    have h8 := (tw_tl_mono Em hQ₁ ζ).trans hsm
    unfold tw_tl at h8
    rwa [hζ] at h8
  calc _ ≤ e * ‖f₀‖ + (2 * δ + 3 * e * ‖f₀‖) + 2 * e * ‖f₀‖ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a3 h6)) h7)
    _ = _ := by ring

/-- If a factor is not used by the product map, the adjoint is small on occupied vectors. -/
theorem tw_adj_nonsurj (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hL : 0 < L) (N : RowF Em A₀ L b β B) {j : κ} (hj : ∀ i, β i ≠ j) {y : T.HH κ} (hy : T.Occupied y) :
    ‖ContinuousLinearMap.adjoint (S.Kread ω β B) (Em.emb κ y)‖ ≤ err L * ‖y‖ := by
  classical
  set a := ContinuousLinearMap.adjoint (S.Kread ω β B) (Em.emb κ y) with ha
  have h1 : ∀ n : ℕ, ‖a‖ ^ 2 ≤ err L * ‖a‖ * ‖y‖ + 2 * ‖a‖ * ‖y‖ * Real.exp (-T.m) ^ n := fun n => by
    let t : κ → ℝ := fun i => if i = j then (n : ℝ) else 0
    have ht0 : ∀ i, 0 ≤ t i := fun i => by simp only [t]; split_ifs <;> positivity
    have htβ : t ∘ β = fun _ => 0 := funext fun i => ite_eq_right (hj i)
    have h2 := N.read.heat t a
    rw [htβ, K_heat_zero hIn hω, N.read'.sub B (sub_nbhd (by positivity) B)] at h2
    have h3 : (‖a‖ : ℂ) ^ 2 = ⟪S.Kread ω β B a, Em.emb κ y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ha, inner_self_eq_norm_sq_to_K]; rfl
    have h4 : ⟪S.Kread ω β B a, Em.emb κ y⟫_ℂ = -⟪S.Kheat ω t (S.Kread ω β B a) - S.Kread ω β B a, Em.emb κ y⟫_ℂ + ⟪S.Kread ω β B a, Em.emb κ (T.heatH t y)⟫_ℂ := by
      rw [Em.emb_heat κ t y ht0, ← K_heat_symm hIn hω, inner_sub_left]; ring
    have h5 : ‖a‖ ^ 2 = ‖⟪S.Kread ω β B a, Em.emb κ y⟫_ℂ‖ := by rw [← h3, norm_pow, Complex.norm_real, norm_norm]
    rw [h5, h4]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [(Em.emb κ).norm_map]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [(Em.emb κ).norm_map]
      calc _ ≤ (2 * ‖a‖) * (Real.exp (-T.m) ^ n * ‖y‖) := mul_le_mul (N.read.norm a) (tw_heat_occ hy ht0 (ite_eq_left rfl)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have h2 : ‖a‖ ^ 2 ≤ err L * ‖a‖ * ‖y‖ + 0 := ge_of_tendsto' ((tw_exp_tendsto T (2 * ‖a‖ * ‖y‖)).const_add _) h1
  have he := err_pos L
  by_contra hc
  push Not at hc
  have h3 : 0 < ‖a‖ := lt_of_le_of_lt (by positivity) hc
  nlinarith

/-- The parts of a vector with a vacuum in some factor are small if the product map uses all factors. -/
theorem tw_part_occ (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N : RowF Em A₀ L b β B) (hβ : Function.Surjective β) (ζ : T.HH κ) {ρ : T.HH ν}
    (hρ : ρ = T.occ (Em.back ν (ContinuousLinearMap.adjoint (S.Kread ω β B) (Em.emb κ (ζ - T.occ ζ))))) :
    ‖ρ‖ ^ 2 ≤ 2 ^ Fintype.card κ * ((err L * ‖ρ‖ + 2 * tw_tl Em B ρ) * ‖ζ‖) := by
  classical
  have he := err_pos L
  have ho : T.Occupied ρ := by rw [hρ]; exact occupied_occ T _ _
  have ho' : T.occ ρ = ρ := ho
  set k := S.Kread ω β B (Em.emb ν ρ) with hk
  have h1 : (‖ρ‖ : ℂ) ^ 2 = ⟪k, Em.emb κ (ζ - T.occ ζ)⟫_ℂ := by
    have h2 : (‖ρ‖ : ℂ) ^ 2 = ⟪ρ, ρ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; rfl
    rw [h2]
    calc ⟪ρ, ρ⟫_ℂ = ⟪ρ, T.occ (Em.back ν (ContinuousLinearMap.adjoint (S.Kread ω β B) (Em.emb κ (ζ - T.occ ζ))))⟫_ℂ := congrArg (fun r => ⟪ρ, r⟫_ℂ) hρ
      _ = ⟪T.occ ρ, Em.back ν (ContinuousLinearMap.adjoint (S.Kread ω β B) (Em.emb κ (ζ - T.occ ζ)))⟫_ℂ := (occ_inner _ _).symm
      _ = ⟪k, Em.emb κ (ζ - T.occ ζ)⟫_ℂ := by
        rw [ho']
        unfold ScalingLimit.Embedding.back
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
        rfl
  have h2 := tw_expand (((innerSL ℂ k)).comp (Em.emb κ).toContinuousLinearMap) ζ (M := (err L * ‖ρ‖ + 2 * tw_tl Em B ρ) * ‖ζ‖) (N := fun n => 2 * ‖ρ‖ * ‖ζ‖ * Real.exp (-T.m) ^ n)
    (by have := tw_tl_nonneg Em B ρ; positivity) (fun n => by positivity) (tw_exp_tendsto T _) fun n J hJ => ?_
  · have h3 : ‖ρ‖ ^ 2 = ‖⟪k, Em.emb κ (ζ - T.occ ζ)⟫_ℂ‖ := by rw [← h1, norm_pow, Complex.norm_real, norm_norm]
    rw [h3]; exact h2
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ J := by
      by_contra hc; push Not at hc; exact hJ (Finset.eq_univ_iff_forall.2 hc)
    obtain ⟨i, hi⟩ := hβ j
    set t : κ → ℝ := fun i => if i ∈ J then 0 else (n : ℝ) with ht
    have ht0 : ∀ i, 0 ≤ t i := fun i => by simp only [t]; split_ifs <;> positivity
    change ‖⟪k, Em.emb κ (T.heatH t ζ)⟫_ℂ‖ ≤ _
    rw [Em.emb_heat κ t ζ ht0, ← K_heat_symm hIn hω]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(Em.emb κ).norm_map]
    have h4 := N.read.heat t (Em.emb ν ρ)
    rw [(Em.emb ν).norm_map] at h4
    have h5 : ‖S.Kheat ω (t ∘ β) (S.KE ω B (Em.emb ν ρ))‖ ≤ tw_tl Em B ρ + Real.exp (-T.m) ^ n * ‖ρ‖ := by
      have e1 : S.Kheat ω (t ∘ β) (S.KE ω B (Em.emb ν ρ)) = Em.emb ν (T.heatH (t ∘ β) ρ) - S.Kheat ω (t ∘ β) (Em.emb ν ρ - S.KE ω B (Em.emb ν ρ)) := by
        rw [Em.emb_heat ν (t ∘ β) ρ fun i => ht0 (β i), map_sub]; abel
      rw [e1, add_comm]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_Kheat_apply_le S _ _))
      rw [(Em.emb ν).norm_map]
      exact tw_heat_occ (j := i) ho (fun i => ht0 _) (by simp only [Function.comp_apply, hi, t]; exact ite_eq_right hj)
    have h6 := (N.read'.norm (S.Kheat ω (t ∘ β) (S.KE ω B (Em.emb ν ρ)))).trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
    have h7 : ‖S.Kheat ω t k‖ ≤ err L * ‖ρ‖ + 2 * (tw_tl Em B ρ + Real.exp (-T.m) ^ n * ‖ρ‖) := by
      have := norm_add_le (S.Kheat ω t k - S.Kread ω β (nbhd (L ^ (1 / 3 : ℝ) / 3) B) (S.Kheat ω (t ∘ β) (S.KE ω B (Em.emb ν ρ)))) (S.Kread ω β (nbhd (L ^ (1 / 3 : ℝ) / 3) B) (S.Kheat ω (t ∘ β) (S.KE ω B (Em.emb ν ρ))))
      rw [sub_add_cancel] at this
      exact this.trans (add_le_add h4 h6)
    refine (mul_le_mul_of_nonneg_right h7 (norm_nonneg _)).trans (le_of_eq ?_)
    ring

/-! ### Readings -/

/-- **A product map** maps a localized vector of bounded energy near a vector of the limit theory of bounded energy. -/
theorem tw_read (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hL : 0 < L) (N : RowF Em A₀ L b β B) {F : ℝ → ℝ} (hF : Cl T.m A₀ L b' F) (hb : b' ≤ b) {y : T.HH ν} (hy : funOf F (T.stepH ν) y = y) :
    ∃ y₁ : T.HH κ, EnergiesIn (T.stepH κ) (Set.Iic b') y₁ ∧ ‖S.Kread ω β B (Em.emb ν y) - Em.emb κ y₁‖ ≤ 8 * tw_tl Em B y + 2 * err L * ‖y‖ := by
  have hm := T.m_pos
  have hm4 : 0 < T.m / 4 := by positivity
  have hF1 := hF.mono hb
  obtain ⟨⟨Λ, -, -, hG⟩, hF01⟩ := hF
  have hBB : B ⊆ nbhd (L ^ (1 / 3 : ℝ) / 3) B := sub_nbhd (by positivity) B
  have hff : funOf F (KH1 S ω ν) (Em.emb _ y) = Em.emb _ y := by rw [← emb_funOf Em hm4 hG, hy]
  have hbd : Bornology.IsBounded (Prod.snd '' Clus.imgReg β B) := by
    refine N.bdd.subset ?_
    rintro _ ⟨z, ⟨i, -, hi⟩, rfl⟩
    exact ⟨(i, z.2), hi, rfl⟩
  have h1 := read_core (β := β) (B := B) (B' := nbhd (L ^ (1 / 3 : ℝ) / 3) B) (e := err L) (funOf_K_norm hIn.lattice hω hF01) (funOf_K_norm hIn.lattice hω hF01) N.read'.norm
    (fun B₁ hB₁ f => N.read'.sub B₁ (hB₁.trans hBB) f) (A := B) (X := Clus.imgReg β B) subset_rfl (fun x hx => ⟨x.1, rfl, hx⟩) (N.read.reg _) (N.energy F hF1) hff le_rfl
  obtain ⟨y₁, hy₁, hE⟩ := exists_low Em hIn hω hm4 hG hbd (S.Kread ω β B (Em.emb ν y))
  rw [← hy₁, (Em.emb ν).norm_map] at h1
  exact ⟨y₁, hE, h1⟩

/-- Vectors near the limit theory are changed little by the projection to it. -/
theorem emb_back_near (f : S.KK ω κ) (y : T.HH κ) : ‖Em.emb κ (Em.back κ f) - f‖ ≤ 2 * ‖f - Em.emb κ y‖ := by
  have e : Em.emb κ (Em.back κ f) - f = Em.emb κ (Em.back κ (f - Em.emb κ y)) - (f - Em.emb κ y) := by
    rw [map_sub, back_emb, map_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [(Em.emb κ).norm_map]
  linarith [back_norm Em (f - Em.emb κ y)]

end part

end Steps
end IsingCompleteness
