-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockVanishDat
public import IsingCompleteness.Calculus.BlockVanishBump

/-!
# One localized vector: symbols that vanish, and products of symbols with disjoint supports

All data are functions with values in the numbers. The cutoffs that do not change a localized vector are the one of the energies and momenta (without an error) and, for every cluster and both directions, the average of the boosts with the function `g₁`.
-/

@[expose] public section

namespace IsingCompleteness.Van
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter Quant LimB Steps

/-- The negligible number: `L ^ (-(M + 1) / 4000)` from Taylor's formula of the order `M`, and `L ^ (-N₁)` from the approximations. -/
noncomputable def ngl (L : ℝ) (M N₁ : ℕ) : ℝ := L ^ (-(((M + 1 : ℕ) : ℝ) / 4000)) + L ^ (-(N₁ : ℝ))

theorem ngl_nonneg {L : ℝ} (hL : 0 ≤ L) (M N₁ : ℕ) : 0 ≤ ngl L M N₁ := add_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hL _)

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **Products of data with disjoint supports are negligible on a localized vector.** -/
theorem opn_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n : ℕ) (Y₀ s₀ c₀ : ℝ) (hY₀ : 0 < Y₀) (hs₀ : 0 < s₀) (hc₀ : 0 < c₀) (m M N₁ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ (hL : L ≠ 0) (y : Fin n → Plane) (N : ℝ) (u : T.HH (Fin n)), Lev Em y Y₀ (s₀ * L) (Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * N) N u → ∀ τ : Fin m → Dat (Quant.Par n) (Bd (T.HH (Fin n))),
      (∀ i, (τ i).Comm (Gam T y L hL)) → (∀ l, ∃ i, (τ i).VanAt l) → ‖Dat.opn (Gam T y L hL) τ u‖ ≤ C * (∏ i, (τ i).momN (M + 1)) * ngl L M N₁ * N := by
  obtain ⟨υ, hυ⟩ := exists_bump (Fin n → E₁)
  obtain ⟨C₁, hC₁, hsm⟩ := smooth_approx Em hIn hω Y₀ s₀ c₀ hY₀ hs₀ hc₀ n N₁ hυ
  obtain ⟨C₂, hC₂, c, hc, hopn⟩ := (qGroup n).opn_avg hυ.smooth hυ.supp m M
  refine ⟨C₁ + C₂ * C₁, by positivity, ?_⟩
  filter_upwards [hsm, ev_avg (qGroup n).ρ c (qGroup n).ρ_spec.1 hc] with L hsm hnum hL y N u hu τ hcomm hvan
  obtain ⟨hL1, hs0, k1, k2, k3⟩ := hnum
  have hL0 : 0 < L := by linarith
  have hN := Lev.N_nonneg hu
  set Γ := Gam T y L hL with hΓ
  obtain ⟨v', hv1, hv2⟩ := hsm hL y N u hu
  set s := L⁻¹ * sig L with hsd
  set θ := L ^ (-(1 / 4000) : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hL0 _
  set p := ∏ i, (τ i).momN (M + 1) with hp
  have hp0 : 0 ≤ p := Finset.prod_nonneg fun i _ => (τ i).momN_nonneg _
  have hp1 : ∏ i, (τ i).momN 0 ≤ p := Finset.prod_le_prod₀ (fun i _ => (τ i).momN_nonneg _) fun i _ => (τ i).momN_mono (Nat.zero_le _)
  have e1 : Dat.opn Γ τ u = Dat.opn Γ τ (u - Γ.avg υ s v') + Dat.opn Γ τ (Γ.avg υ s v') := by rw [Dat.opn_sub]; abel
  have h1 : ‖Dat.opn Γ τ (u - Γ.avg υ s v')‖ ≤ p * (C₁ * L ^ (-(N₁ : ℝ)) * N) := (Dat.norm_opn_le Γ τ _).trans (mul_le_mul hp1 hv2 (norm_nonneg _) hp0)
  have h2 : ‖Dat.opn Γ τ (Γ.avg υ s v')‖ ≤ C₂ * θ ^ (M + 1) * p * (C₁ * N) :=
    (hopn s L⁻¹ θ hs0 (inv_pos.2 hL0) hθ0 k1 k2 k3 _ Γ v' τ hcomm hvan).trans (mul_le_mul_of_nonneg_left hv1 (by positivity))
  have e2 : θ ^ (M + 1) = L ^ (-(((M + 1 : ℕ) : ℝ) / 4000)) := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
  rw [e2] at h2
  rw [e1, ngl]
  set a := L ^ (-(((M + 1 : ℕ) : ℝ) / 4000))
  set b := L ^ (-(N₁ : ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg hL0.le _
  have hb : 0 ≤ b := Real.rpow_nonneg hL0.le _
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have g1 : 0 ≤ C₁ * p * a * N := by positivity
  have g2 : 0 ≤ C₂ * C₁ * p * b * N := by positivity
  calc p * (C₁ * b * N) + C₂ * a * p * (C₁ * N) ≤ p * (C₁ * b * N) + C₂ * a * p * (C₁ * N) + C₁ * p * a * N + C₂ * C₁ * p * b * N := by linarith
    _ = _ := by ring

/-- Two factors. -/
theorem dis_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n : ℕ) (Y₀ s₀ c₀ : ℝ) (hY₀ : 0 < Y₀) (hs₀ : 0 < s₀) (hc₀ : 0 < c₀) (M N₁ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ (hL : L ≠ 0) (y : Fin n → Plane) (N : ℝ) (u : T.HH (Fin n)), Lev Em y Y₀ (s₀ * L) (Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * N) N u → ∀ σ τ : Dat (Quant.Par n) (Bd (T.HH (Fin n))),
      σ.Comm (Gam T y L hL) → τ.Comm (Gam T y L hL) → (∀ l, σ.VanAt l ∨ τ.VanAt l) → ‖σ.op (Gam T y L hL) (τ.op (Gam T y L hL) u)‖ ≤ C * (σ.momN (M + 1) * τ.momN (M + 1)) * ngl L M N₁ * N := by
  obtain ⟨C, hC, h⟩ := opn_one Em hIn hω n Y₀ s₀ c₀ hY₀ hs₀ hc₀ 2 M N₁
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with L h hL y N u hu σ τ hσ hτ hdis
  have h1 := h hL y N u hu ![σ, τ] (fun i => by fin_cases i; exacts [hσ, hτ]) fun l => by
    rcases hdis l with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  rw [Fin.prod_univ_two] at h1
  exact h1

/-! ### The cutoffs -/

/-- The variable of the position in the direction `j`. -/
def kIx (j : Fin 2) : Fin 5 := if j = 0 then 3 else 4

/-- The parameters of the boosts of the cluster `i` in the direction `j`. -/
noncomputable def etaB {n : ℕ} (i : Fin n) (j : Fin 2) (r : ℝ) : ℝ →L[ℝ] Quant.Par n := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (i, kIx j) r)

theorem etaB_apply {n : ℕ} (i : Fin n) (j : Fin 2) (r t : ℝ) (q : Fin n × Fin 5) : etaB i j r t q = if q = (i, kIx j) then t * r else 0 := by
  change t • (EuclideanSpace.single (i, kIx j) r : Quant.Par n) q = _
  rw [PiLp.single_apply]
  split_ifs <;> simp

theorem inner_etaB {n : ℕ} (i : Fin n) (j : Fin 2) (r t : ℝ) (l : Quant.Par n) : ⟪l, etaB i j r t⟫_ℝ = t * (l (i, kIx j) * r) := by
  change ⟪l, t • (EuclideanSpace.single (i, kIx j) r : Quant.Par n)⟫_ℝ = _
  rw [inner_smul_right, EuclideanSpace.inner_single_right]
  simp [mul_comm]

/-- The cutoff of one position. -/
noncomputable def cutB (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ} (i : Fin n) (j : Fin 2) (r : ℝ) : Dat (Quant.Par n) (Bd X) := Dat.ofLin X g₁ (etaB i j r)

/-- The cutoff vanishes for large variables. -/
theorem cutB_van (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {n : ℕ} (i : Fin n) (j : Fin 2) (r : ℝ) {l : Quant.Par n} (hl : 2 < |l (i, kIx j) * r|) : (cutB X i j r).VanAt l := by
  have h1 : ∀ᶠ l' : Quant.Par n in nhds l, 2 < |l' (i, kIx j) * r| :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun l' : Quant.Par n => |l' (i, kIx j) * r|)).mem_nhds hl
  filter_upwards [h1] with l' hl'
  change (Dat.ofLin X g₁ (etaB i j r)).sym l' = 0
  rw [Dat.sym_ofLin]
  simp only [inner_etaB]
  rw [g₁_zero _ hl'.le, zero_smul]

/-- The cutoff is the average of the boosts. -/
theorem cutB_op {n : ℕ} (y : Fin n → Plane) {L : ℝ} (hL : L ≠ 0) (i : Fin n) (j : Fin 2) (r : ℝ) (x : T.HH (Fin n)) :
    (cutB (T.HH (Fin n)) i j r).op (Gam T y L hL) x = av (Blk.spd (Blk.elF T y (i, if j = 0 then 3 else 4)) (r / L)) x := by
  rw [cutB, Dat.op_ofLin, av_apply]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  congr 1
  change _ = (Blk.elF T y (i, if j = 0 then 3 else 4)).op (r / L * t) x
  rw [Blk.elF_boost, boostH_expo hL, Gam, tRep_expo]
  congr 2
  funext i'
  congr 1
  have h0 : ∀ k : Fin 5, k.1 < 3 → k ≠ kIx j := fun k hk => by unfold kIx; split_ifs <;> (rintro rfl; revert hk; decide)
  have e0 : ∀ k : Fin 5, k.1 < 3 → prj n (etaB i j r t) i' k = 0 := fun k hk => by
    rw [prj_apply, etaB_apply, if_neg fun h => h0 k hk (congrArg Prod.snd h)]
  have e1 : ∀ k : Fin 5, prj n (etaB i j r t) i' k = if k = kIx j then L * (Pi.single i (r / L * t) : Fin n → ℝ) i' else 0 := fun k => by
    rw [prj_apply, etaB_apply]
    by_cases hi : i' = i
    · subst hi
      rw [Pi.single_eq_same]
      simp only [Prod.mk.injEq, true_and]
      split_ifs
      · field_simp
      · rfl
    · rw [Pi.single_eq_of_ne hi, mul_zero, ite_self, if_neg fun h => hi (congrArg Prod.fst h)]
  change toA (prj n (etaB i j r t) i') = _
  unfold toA
  rw [e0 0 (by decide), e0 1 (by decide), e0 2 (by decide), e1 3, e1 4]
  fin_cases j <;> simp [kIx] <;> rfl

/-- **The cutoffs of the positions do not change a localized vector.** -/
theorem cutB_id (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ : ℝ) (hY : T.m ≤ Y₀) : ∃ C₁ ≥ 1, ∀ (n : ℕ) (s₀ c₀ : ℝ), 0 < s₀ → 0 < c₀ → ∀ N₁ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ (hL : L ≠ 0) (y : Fin n → Plane) (N : ℝ) (u : T.HH (Fin n)), Lev Em y Y₀ (s₀ * L) (Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * N) N u → ∀ i j,
      ‖(cutB (T.HH (Fin n)) i j (C₁ * s₀)⁻¹).op (Gam T y L hL) u - u‖ ≤ C * L ^ (-(N₁ : ℝ)) * N := by
  obtain ⟨C₁, hC₁, hcen⟩ := centre_av Em hIn hω Y₀ hY
  refine ⟨C₁, hC₁, fun n s₀ c₀ hs₀ hc₀ N₁ => ?_⟩
  obtain ⟨C, D, L₀, hC, hD, hL₀, h⟩ := hcen N₁ n
  obtain ⟨C₂, hC₂, hbd⟩ := Blk.pow_exp_bdd (D + N₁) (1 / 20) c₀ (by norm_num) hc₀
  refine ⟨C * (1 + C₂), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₀, ev_rpow s₀⁻¹ (1 / 2) (by norm_num), ev_rpow s₀ 1 one_pos] with L hLL h1 h2 hL y N u hu i j
  have hL1 : 1 ≤ L := h1.1
  have hL0 : 0 < L := by linarith
  have h1 := h1.2
  have h2 := h2.2
  rw [Real.rpow_one] at h2
  have hN := Lev.N_nonneg hu
  have r1 : L ^ (1 / 2 : ℝ) ≤ s₀ * L := by
    have e1 : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
    have e2 : 1 ≤ s₀ * L ^ (1 / 2 : ℝ) := by rwa [inv_le_iff_one_le_mul₀' hs₀] at h1
    have e3 : 0 < L ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    calc L ^ (1 / 2 : ℝ) = 1 * L ^ (1 / 2 : ℝ) := (one_mul _).symm
      _ ≤ (s₀ * L ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) := by gcongr
      _ = s₀ * L := by rw [mul_assoc, ← e1]
  have r2 : s₀ * L ≤ L ^ (2 : ℝ) := by
    have e1 : L ^ (2 : ℝ) = L * L := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; gcongr
  have h3 := h L hLL (Fin n) i j y (s₀ * L) _ u (by simp) r1 r2 hu.E_nonneg hu.occ hu.en hu.loc
  have e4 : (C₁ * (s₀ * L))⁻¹ = (C₁ * s₀)⁻¹ / L := by rw [← mul_assoc, mul_inv, div_eq_mul_inv]
  rw [cutB_op, norm_sub_rev, ← e4]
  refine h3.trans ?_
  have hp : 0 < L ^ (-(N₁ : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have h5 : L ^ D * Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) ≤ C₂ * L ^ (-(N₁ : ℝ)) := by
    have e5 : L ^ D = L ^ (D + N₁) * L ^ (-(N₁ : ℝ)) := by rw [← Real.rpow_add hL0]; congr 1; ring
    calc L ^ D * Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) = L ^ (D + N₁) * Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * L ^ (-(N₁ : ℝ)) := by rw [e5]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbd L hL1) hp.le
  calc C * (L ^ (-(N₁ : ℝ)) * ‖u‖ + L ^ D * (Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * N)) = C * (L ^ (-(N₁ : ℝ)) * ‖u‖ + (L ^ D * Real.exp (-(c₀ * L ^ (1 / 20 : ℝ)))) * N) := by ring
    _ ≤ C * (L ^ (-(N₁ : ℝ)) * N + (C₂ * L ^ (-(N₁ : ℝ))) * N) := by gcongr; exact hu.nm
    _ = _ := by ring

/-- A product of operators that almost fix a vector. -/
theorem opn_tele {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔾 : LocGroup E V} {h : ℝ} (Γ : LocRep 𝔾 h X) (u : X) {P e : ℝ} (hP : 1 ≤ P) (he : 0 ≤ e) : ∀ (k : ℕ) (Q : Fin k → Dat V (Bd X)),
      (∀ i, (Q i).momN 0 ≤ P) → (∀ i, ‖(Q i).op Γ u - u‖ ≤ e) → ‖Dat.opn Γ Q u - u‖ ≤ P ^ k * (k * e) := by
  intro k
  induction k with
  | zero => intro Q _ _; simp [Dat.opn]
  | succ k ih =>
    intro Q h2 h3
    have h4 := ih (fun i => Q i.succ) (fun i => h2 i.succ) fun i => h3 i.succ
    have e1 : Dat.opn Γ Q u - u = (Q 0).op Γ (Dat.opn Γ (fun i => Q i.succ) u - u) + ((Q 0).op Γ u - u) := by
      change (Q 0).op Γ _ - u = _
      rw [map_sub]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h5 : ‖(Q 0).op Γ (Dat.opn Γ (fun i => Q i.succ) u - u)‖ ≤ P * (P ^ k * (k * e)) :=
      (((Q 0).op Γ).le_opNorm _).trans (mul_le_mul (((Q 0).norm_op_le Γ).trans (h2 0)) h4 (norm_nonneg _) (by linarith))
    have h6 : e ≤ P ^ (k + 1) * e := le_mul_of_one_le_left he (one_le_pow₀ hP)
    calc _ ≤ P * (P ^ k * (k * e)) + P ^ (k + 1) * e := add_le_add h5 ((h3 0).trans h6)
      _ = _ := by push_cast; ring

/-- **Vanishing, for one vector.** Near every point the symbol of `σ` vanishes, or the energies and momenta are not in the spectrum, or one of the positions is large. -/
theorem van_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ Y : ℝ) (hY₀ : T.m ≤ Y₀) (hY : 0 < Y) (hYY : Y₀ < 11 / 10 * Y) : ∃ C₁ ≥ 1, ∀ (n : ℕ) (s₀ c₀ : ℝ), 0 < s₀ → 0 < c₀ → ∀ M N₁ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (hL : L ≠ 0) (y : Fin n → Plane) (N : ℝ) (u : T.HH (Fin n)), Lev Em y Y₀ (s₀ * L) (Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * N) N u →
      ∀ σ : Dat (Quant.Par n) (Bd (T.HH (Fin n))), σ.Comm (Gam T y L hL) → (∀ l, σ.VanAt l ∨ piE n l ∉ setE n T.m Y ∨ ∃ i j, 2 * (C₁ * s₀) < |l (i, kIx j)|) →
        ‖σ.op (Gam T y L hL) u‖ ≤ C * σ.momN (M + 1) * ngl L M N₁ * N := by
  obtain ⟨C₁, hC₁, hcut⟩ := cutB_id Em hIn hω Y₀ hY₀
  refine ⟨C₁, hC₁, fun n s₀ c₀ hs₀ hc₀ M N₁ => ?_⟩
  have hY₀' : 0 < Y₀ := T.m_pos.trans_le hY₀
  obtain ⟨C₃, hC₃, hcut⟩ := hcut n s₀ c₀ hs₀ hc₀ N₁
  set X := T.HH (Fin n) with hX
  set m := Fintype.card (Fin n × Fin 2) with hm
  let e : Fin m ≃ Fin n × Fin 2 := (Fintype.equivFin (Fin n × Fin 2)).symm
  set r := (C₁ * s₀)⁻¹ with hr
  have hr0 : 0 < C₁ * s₀ := by positivity
  set Q : Fin (m + 1) → Dat (Quant.Par n) (Bd X) := Fin.cons (Dat.ofLin X (gE n T.m_pos hY) (etaE n)) fun k => cutB X (e k).1 (e k).2 r with hQ
  obtain ⟨C₂, hC₂, hopn⟩ := opn_one Em hIn hω n Y₀ s₀ c₀ hY₀' hs₀ hc₀ (m + 1 + 1) M N₁
  set p := ∏ i, (Q i).momN (M + 1) with hp
  have hp0 : 0 ≤ p := Finset.prod_nonneg fun i _ => (Q i).momN_nonneg _
  set P := 1 + ∑ i, (Q i).momN 0 with hPd
  have hP : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (Q i).momN_nonneg _)
  have hQP : ∀ i, (Q i).momN 0 ≤ P := fun i =>
    (Finset.single_le_sum (f := fun i => (Q i).momN 0) (fun i _ => (Q i).momN_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨C₂ * p + P ^ (m + 1) * ((m + 1 : ℕ) * C₃), by positivity, ?_⟩
  filter_upwards [hcut, hopn, eventually_ge_atTop 1] with L hcut hopn hL1 hL y N u hu σ hσ hdis
  have hL0 : 0 < L := by linarith
  have hN := Lev.N_nonneg hu
  set Γ := Gam T y L hL with hΓ
  have hb : 0 ≤ L ^ (-(N₁ : ℝ)) := Real.rpow_nonneg hL0.le _
  have hbn : L ^ (-(N₁ : ℝ)) ≤ ngl L M N₁ := le_add_of_nonneg_left (Real.rpow_nonneg hL0.le _)
  have hn0 := ngl_nonneg hL0.le M N₁
  have hA0 := σ.momN_nonneg (M + 1)
  have hA1 : σ.momN 0 ≤ σ.momN (M + 1) := σ.momN_mono (Nat.zero_le _)
  have he0 : 0 ≤ C₃ * L ^ (-(N₁ : ℝ)) * N := by positivity
  have hQu : ∀ i, ‖(Q i).op Γ u - u‖ ≤ C₃ * L ^ (-(N₁ : ℝ)) * N := fun i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · have h1 : (Dat.ofLin X (gE n T.m_pos hY) (etaE n)).op Γ u = u := cutE_id y L hL hY hYY hu.occ hu.en
      change ‖(Dat.ofLin X (gE n T.m_pos hY) (etaE n)).op Γ u - u‖ ≤ _
      rw [h1, sub_self, norm_zero]; exact he0
    · exact hcut hL y N u hu (e k).1 (e k).2
  have hQc : ∀ i, (Q i).Comm Γ := fun i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact Dat.comm_ofLin _ _ Γ
    · exact Dat.comm_ofLin _ _ Γ
  have h1 := hopn hL y N u hu (Fin.cons σ Q) (fun i => by refine Fin.cases ?_ (fun k => ?_) i; exacts [hσ, hQc k]) fun l => by
    rcases hdis l with h | h | ⟨i, j, h⟩
    · exact ⟨0, h⟩
    · refine ⟨1, ?_⟩
      have h1 : ∀ᶠ l' in nhds l, piE n l' ∉ setE n T.m Y := ((setE_closed n T.m Y).isOpen_compl.preimage (piE n).continuous).mem_nhds h
      filter_upwards [h1] with l' hl'
      change (Dat.ofLin X (gE n T.m_pos hY) (etaE n)).sym l' = 0
      rw [Dat.sym_ofLin, symE]
      have : chiE n T.m Y (piE n l') = 0 := by by_contra hne; exact hl' (chiE_supp T.m_pos hY hne)
      rw [this, Complex.ofReal_zero, zero_smul]
    · refine ⟨(e.symm (i, j)).succ.succ, ?_⟩
      change (cutB X (e (e.symm (i, j))).1 (e (e.symm (i, j))).2 r).VanAt l
      rw [e.apply_symm_apply]
      refine cutB_van X i j r ?_
      rw [abs_mul, hr, abs_of_pos (inv_pos.2 hr0), ← div_eq_mul_inv, lt_div_iff₀ hr0]
      exact h
  have h2 : Dat.opn Γ (Fin.cons σ Q : Fin (m + 1 + 1) → Dat (Quant.Par n) (Bd X)) u = σ.op Γ (Dat.opn Γ Q u) := rfl
  have h3 : ∏ i, ((Fin.cons σ Q : Fin (m + 1 + 1) → Dat (Quant.Par n) (Bd X)) i).momN (M + 1) = σ.momN (M + 1) * p := by rw [Fin.prod_univ_succ]; rfl
  rw [h2, h3] at h1
  have h4 := opn_tele Γ u hP he0 (m + 1) Q hQP hQu
  have h5 : ‖σ.op Γ (Dat.opn Γ Q u - u)‖ ≤ σ.momN (M + 1) * (P ^ (m + 1) * ((m + 1 : ℕ) * (C₃ * L ^ (-(N₁ : ℝ)) * N))) :=
    ((σ.op Γ).le_opNorm _).trans (mul_le_mul ((σ.norm_op_le Γ).trans hA1) h4 (norm_nonneg _) hA0)
  have e2 : σ.op Γ u = σ.op Γ (Dat.opn Γ Q u) - σ.op Γ (Dat.opn Γ Q u - u) := by rw [map_sub]; abel
  rw [e2]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h5).trans ?_)
  have h6 : σ.momN (M + 1) * (P ^ (m + 1) * ((m + 1 : ℕ) * (C₃ * L ^ (-(N₁ : ℝ)) * N))) ≤ σ.momN (M + 1) * (P ^ (m + 1) * ((m + 1 : ℕ) * (C₃ * ngl L M N₁ * N))) := by gcongr
  refine (add_le_add le_rfl h6).trans (le_of_eq ?_)
  ring

end

end IsingCompleteness.Van
