-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionNear
public import IsingCompleteness.Calculus.MotionSynth

/-!
# `gridCut_fits` and `expo_state`

The proofs of these statements of `Calculus/Frame.lean`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Grids -/

theorem gridCut_fits (ℓ ϱ : ℝ) (a : Plane) (hϱ : 0 ≤ ϱ) (hℓ : 0 < ℓ) : (gridCut ℓ ϱ a).Fits ℓ (2 * ϱ) := by
  refine ⟨fun c x hx => ?_, fun c c' hcc x hx y hy => ?_⟩
  · have h : dist x ((gridCut ℓ ϱ a).z c) ≤ ℓ / 2 - ϱ := hx
    exact h.trans (by linarith)
  · have h1 : dist x ((gridCut ℓ ϱ a).z c) ≤ ℓ / 2 - ϱ := hx
    have h2 : dist y ((gridCut ℓ ϱ a).z c') ≤ ℓ / 2 - ϱ := hy
    have h3 : ℓ ≤ dist ((gridCut ℓ ϱ a).z c) ((gridCut ℓ ϱ a).z c') := by
      have key : ∀ (b : ℝ) (m m' : ℤ), m ≠ m' → ℓ ≤ dist (b + ℓ * (m + 1 / 2)) (b + ℓ * (m' + 1 / 2)) := fun b m m' hm => by
        rw [Real.dist_eq, show b + ℓ * (m + 1 / 2) - (b + ℓ * (m' + 1 / 2)) = ℓ * ((m - m' : ℤ) : ℝ) by push_cast; ring, abs_mul, abs_of_pos hℓ]
        have h4 : (1 : ℝ) ≤ |((m - m' : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
        exact le_mul_of_one_le_right hℓ.le h4
      rcases c with ⟨c₁, c₂⟩
      rcases c' with ⟨d₁, d₂⟩
      by_cases h5 : c₁ = d₁
      · have h6 : c₂ ≠ d₂ := fun h => hcc (by rw [h5, h])
        exact (key a.2 c₂ d₂ h6).trans (le_max_right _ _)
      · exact (key a.1 c₁ d₁ h5).trans (le_max_left _ _)
    have h4 := dist_triangle4 ((gridCut ℓ ϱ a).z c) x y ((gridCut ℓ ϱ a).z c')
    rw [dist_comm _ x] at h4
    linarith

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem expo_occupied {ι : Type} [Fintype ι] (z₀ : ι → Plane) (L : ℝ) (a : ι → Vec3 × (ℝ × ℝ)) {v : T.HH ι} (hv : T.Occupied v) : T.Occupied ((HT.map fun i => T.expo (z₀ i) L (a i)) v) :=
  occupied_map (fun i => occ1_comm (T.expo_vac (z₀ i) L (a i)) (T.expo_norm (z₀ i) L (a i))) hv

theorem map_empty {ι : Type} [Fintype ι] [IsEmpty ι] (B : ι → T.H →L[ℂ] T.H) (v : T.HH ι) : HT.map B v = v := by
  have e : HT.map B = ContinuousLinearMap.id ℂ (T.HH ι) := Eq.trans (congrArg HT.map (funext fun i => isEmptyElim i)) HT.map_id
  rw [e]
  rfl

/-- The numbers of six small boosts. -/
theorem small_l {C w L u : ℝ} (hC : 1 ≤ C) (hw : 1 ≤ w) (hu : 1 ≤ u) (hL : L = u ^ 100) (h : 12 * C * w ≤ u ^ 50) (n : ℕ) (hn : n ≤ 6) : Real.exp (n * (C * w / L)) ≤ 1 + (u ^ 50)⁻¹ := by
  have hu50 : 0 < u ^ 50 := by positivity
  have hL0 : 0 < L := by rw [hL]; positivity
  have h1 : 1 ≤ u ^ 50 := one_le_pow₀ hu
  have h2 : 12 * (C * w / L) ≤ (u ^ 50)⁻¹ := by
    rw [← mul_div_assoc, div_le_iff₀ hL0, hL, show u ^ 100 = u ^ 50 * u ^ 50 by ring, inv_mul_cancel_left₀ hu50.ne']
    linarith
  have h3 : (u ^ 50)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hx0 : 0 ≤ C * w / L := by positivity
  have h4 : (n : ℝ) * (C * w / L) ≤ 6 * (C * w / L) := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hx0
  have h5 : |6 * (C * w / L)| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have h6 := Real.abs_exp_sub_one_le h5
  rw [abs_of_nonneg (show 0 ≤ 6 * (C * w / L) by positivity)] at h6
  have h7 := (abs_le.1 h6).2
  linarith [Real.exp_le_exp.2 h4]

set_option maxHeartbeats 800000 in
-- many constants
/-- **Small motions keep states localized**: `expo_state` of `Calculus/Frame.lean`. -/
theorem expo_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₁ : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ c L₀ : ℝ, 0 < c ∧ ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Set (ι × Plane)) (z₀ : ι → Plane) (a : ι → Vec3 × (ℝ × ℝ)) (v : T.HH ι) (ε Y' : ℝ),
    Fintype.card ι ≤ n₁ → (∀ i, ‖a i‖ ≤ L ^ (2 * δ)) → A ⊆ balls z₀ (fun _ => L ^ (1 + 2 * δ)) → T.Occupied v → Y' ≤ Y → EnergiesIn (T.stepH ι) (Set.Iic Y') v → OnReg Em A ε v →
      T.Occupied ((HT.map fun i => T.expo (z₀ i) L (a i)) v) ∧ EnergiesIn (T.stepH ι) (Set.Iic ((1 + L ^ (-(1 / 2) : ℝ)) * Y')) ((HT.map fun i => T.expo (z₀ i) L (a i)) v) ∧
        OnReg Em (IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ)) A) (Real.exp (L ^ (1 / 25 : ℝ)) * ε + Real.exp (-(c * L ^ (1 / 20 : ℝ))) * ‖v‖) ((HT.map fun i => T.expo (z₀ i) L (a i)) v) := by
  obtain ⟨C, c, hC, hc, hfull⟩ := expo_full
  obtain ⟨K, c', u₀, hK, hc', hu₀, H⟩ := fullM_u (Em := Em) hIn hω (2 * |Y|) 6
  obtain ⟨u₁, hu₁, hspl⟩ := err_split K c' hK hc'
  obtain ⟨L₀, hL₀, hsc⟩ := expo_scales C c δ (max (max u₀ u₁) 6) n₁ hC hc hδ hδ1
  refine ⟨1, L₀, one_pos, fun L hL ι _ _ A z₀ a v ε Y' hcard ha hA ho hY' hE hreg => ?_⟩
  obtain ⟨u, w, hu, hu1, hw1, hw, hLw, h100, h20, h4, h25, -, h50, hwc, hww, hwu, hP⟩ := hsc L hL
  have hu0 : u₀ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu1' : u₁ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu6 : 6 ≤ u := (le_max_right _ _).trans hu
  have hL0 : 0 < L := by rw [h100]; positivity
  have hε : 0 ≤ ε := (norm_nonneg _).trans hreg
  rw [h20, h4, h25, h50]
  refine ⟨expo_occupied z₀ L a ho, ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    rw [map_zero]
    refine ⟨fun g _ _ => map_zero _, ?_⟩
    unfold OnReg
    rw [map_zero, map_zero, sub_zero, norm_zero, norm_zero, mul_zero, add_zero]
    positivity
  have hq : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hY0 : 0 ≤ Y' := le_trans (mul_nonneg (Nat.cast_nonneg _) T.m_pos.le) (occupied_card ho hE hv0)
  have hu50 : 0 ≤ (u ^ 50)⁻¹ := by positivity
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [map_empty]
    refine ⟨EnergiesIn.mono hE (Set.Iic_subset_Iic.2 (by nlinarith)), ?_⟩
    refine (KE_tail_mono (subset_nbhd (by positivity) A) _).trans (hreg.trans ?_)
    have h1 : 1 ≤ Real.exp (u ^ 4) := Real.one_le_exp (by positivity)
    have h2 : 0 ≤ Real.exp (-(1 * u ^ 5)) * ‖v‖ := by positivity
    nlinarith
  have hfst : ∀ i, ‖a i‖ ≤ w := fun i => (ha i).trans_eq hw
  obtain ⟨bs, b, τ, hlen, hbs, hb, hτ, hM⟩ := hfull S T L hL0 ι z₀ a (fun i => (hfst i).trans hwc)
  have hCw : C * w ≤ u := by nlinarith [mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ w by linarith)]
  have hLw1 : 1 ≤ L * w := by
    have : 1 ≤ L := by rw [h100]; exact one_le_pow₀ hu1
    nlinarith
  have hst : St Em (ε / ‖v‖) Y' ‖v‖ A v := ⟨occupied_vac ho, hE, le_rfl, by rw [div_mul_cancel₀ _ hq.ne']; exact hreg⟩
  have hl6 : Real.exp ((6 : ℕ) * (C * w / L)) ≤ 1 + (u ^ 50)⁻¹ := small_l hC hw1 hu1 h100 hwu 6 le_rfl
  have hinv : (u ^ 50)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hball : A ⊆ balls z₀ (fun _ => 2 * (L * w)) := fun x hx => by
    have h1 : dist x.2 (z₀ x.1) ≤ L ^ (1 + 2 * δ) := hA hx
    rw [hLw] at h1
    change dist x.2 (z₀ x.1) ≤ 2 * (L * w)
    linarith
  have hcov : Cov (49 * (1 + 2 * (L * w)) ^ 2 * (Fintype.card ι + 1)) A := (cov_balls z₀ _ (by positivity)).mono le_rfl hball
  have hcov' : Cov (49 * (1 + 2 * (L * w)) ^ 2 * (n₁ + 1)) A := hcov.mono (by gcongr) subset_rfl
  have hMv := hM ι id v
  simp only [id] at hMv
  have hres := H u hu0 ι _ (ε / ‖v‖) ‖v‖ (2 * (L * w)) (C * w / L) Y' z₀ (bs.map fun b => (b.1, fun i => b.2 i)) b τ A v (by rw [List.length_map]; exact hlen.le) hcov' (by positivity) (by linarith) ?_ ?_ (fun i => (hb i).trans ((mul_le_mul_of_nonneg_left (hfst i) (by linarith)).trans hCw))
    (fun i => (hτ i).trans ((mul_le_mul_of_nonneg_left (hfst i) (by linarith)).trans (hCw.trans (le_self_pow₀ hu1 (by norm_num))))) (by positivity) hY0 ?_ hst
  · rw [← hMv] at hres
    refine ⟨EnergiesIn.mono hres.energy (Set.Iic_subset_Iic.2 (mul_le_mul_of_nonneg_right hl6 hY0)), ?_⟩
    refine (KE_tail_mono (nbhd_mono (pow_le_pow_right₀ hu1 (by norm_num)) subset_rfl) _).trans (hres.tail.trans ?_)
    exact hspl u hu1' _ ε ‖v‖ (by positivity) hP hε hq
  · rintro x ⟨y, hy, hxy⟩
    have h1 : dist y (z₀ x.1) ≤ L * w := by have := hA hy; rwa [← hLw]
    have h2 : ((6 : ℕ) : ℝ) * u ^ 22 ≤ L * w := by
      calc ((6 : ℕ) : ℝ) * u ^ 22 ≤ u * u ^ 22 := by push_cast; gcongr
        _ = u ^ 23 := by ring
        _ ≤ u ^ 100 := pow_le_pow_right₀ hu1 (by norm_num)
        _ = L := h100.symm
        _ ≤ _ := le_mul_of_one_le_right hL0.le hw1
    change dist x.2 (z₀ x.1) ≤ 2 * (L * w)
    linarith [dist_triangle x.2 y (z₀ x.1)]
  · intro b' hb'
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb'
    have h1 : ∀ i, |b₀.2 i| ≤ C * w / L := fun i => (hbs b₀ hb₀ i).trans (by gcongr; exact hfst i)
    refine ⟨fun i => (mul_le_mul_of_nonneg_right (h1 i) (by positivity)).trans ?_, h1⟩
    calc C * w / L * (2 * (L * w)) = 2 * C * w * w := by field_simp
      _ ≤ u := hww
  · calc Real.exp ((6 : ℕ) * (C * w / L)) * Y' ≤ 2 * |Y| := mul_le_mul (hl6.trans (by linarith)) (hY'.trans (le_abs_self _)) hY0 (by norm_num)
      _ = _ := rfl

/-- The cells of a name are far from each other, if they belong to the same factor. -/
theorem names_sep {𝒯 : Cutting} {s d : ℝ} (hfit : 𝒯.Fits s d) {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) : SeparatedBy p.fac d (ownCells p.cell) := by
  intro x hx y hy hne hf
  refine hfit.apart _ _ (fun h => hne (p.2.1 (Prod.ext hf h))) _ hx _ hy

set_option maxHeartbeats 1600000 in
-- many constants
/-- **Small motions commute with the product maps**: `part_expo` of `Calculus/Frame.lean`. -/
theorem part_expo (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₀ n₁ : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ c L₀ : ℝ, 0 < c ∧ ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (s : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (𝒩 : Finset (ι × 𝒯.Z))
    (p : Names 𝒯 (ι := ι) 𝒩 n) (z₀ : ι → Plane) (a : ι → Vec3 × (ℝ × ℝ)) (x : T.HH (Fin n)) (ε : ℝ), 𝒯.Fits s (L ^ (1 / 3 : ℝ)) → n ≤ n₀ → Fintype.card ι ≤ n₁ → (∀ i, ‖a i‖ ≤ L ^ (2 * δ)) → (∀ j, 𝒯.D (p.1 j).2 ⊆ {x | dist x (z₀ (p.fac j)) ≤ L ^ (1 + 2 * δ)}) →
      T.Occupied x → EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) x → OnReg Em (ownCells p.cell) ε x → Function.Surjective p.fac →
        ‖(HT.map fun i => T.expo (z₀ i) L (a i)) (Em.readH p.fac p.cell x) - Em.readH p.fac (fun j => {x | ∃ y ∈ p.cell j, dist x y ≤ L ^ (1 / 4 : ℝ)}) ((HT.map fun j => T.expo (z₀ (p.fac j)) L (a (p.fac j))) x)‖ ≤
          Real.exp (L ^ (1 / 25 : ℝ)) * ε + Real.exp (-(c * L ^ (1 / 20 : ℝ))) * ‖x‖ := by
  obtain ⟨C, c, hC, hc, hfull⟩ := expo_full
  obtain ⟨C₀, e₀, hC₀, he₀, hread'⟩ := kread_of (T := T) hIn.lattice hω
  have hread : Reads T ω C₀ e₀ := hread'
  obtain ⟨K, c', u₀, hK, hc', hu₀, H⟩ := pair_fullM_u (Em := Em) hIn hω hC₀ hread (2 * |Y|) 6
  obtain ⟨K₂, c₂, u₂, hK₂, hc₂, hu₂, H2⟩ := read_near (Em := Em) hIn hω hC₀ hread Y
  obtain ⟨u₃, hu₃, hrd⟩ := rd_small (T := T) C₀ 0 hC₀.le le_rfl
  set c₃ := min c' c₂ with hc₃
  obtain ⟨u₁, hu₁, hspl⟩ := err_split (K₂ + (2 + 0) + 1 + K + 1) c₃ (by positivity) (lt_min hc' hc₂)
  obtain ⟨L₀, hL₀, hsc⟩ := expo_scales C c δ (max (max (max u₀ u₁) (max u₂ u₃)) (max 6 e₀)) n₀ hC hc hδ hδ1
  refine ⟨1, L₀, one_pos, fun L hL 𝒯 s ι _ _ n 𝒩 p z₀ a x ε hfit hn hcard ha hD ho hE hreg hsurj => ?_⟩
  obtain ⟨u, w, hu, hu1, hw1, hw, hLw, h100, h20, h4, h25, h33, -, hwc, hww, hwu, hP⟩ := hsc L hL
  have hu0 : u₀ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hu))
  have hu1' : u₁ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hu))
  have hu2 : u₂ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hu))
  have hu3 : u₃ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hu))
  have hu6 : 6 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hue : e₀ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hL0 : 0 < L := by rw [h100]; positivity
  have hε : 0 ≤ ε := (norm_nonneg _).trans hreg
  rw [h20, h4, h25]
  by_cases hx0 : x = 0
  · subst hx0
    rw [map_zero, map_zero, map_zero, map_zero, sub_zero, norm_zero, norm_zero, mul_zero, add_zero]
    positivity
  have hq : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rcases isEmpty_or_nonempty (Fin n) with hν | hν
  · have hι : IsEmpty ι := ⟨fun i => by obtain ⟨j, -⟩ := hsurj i; exact isEmptyElim j⟩
    rw [map_empty, map_empty]
    have e : p.cell = fun j => {x | ∃ y ∈ p.cell j, dist x y ≤ u ^ 25} := funext fun j => isEmptyElim j
    rw [← e, sub_self, norm_zero]
    positivity
  have hfst : ∀ i, ‖a i‖ ≤ w := fun i => (ha i).trans_eq hw
  obtain ⟨bs, b, τ, hlen, hbs, hb, hτ, hM⟩ := hfull S T L hL0 ι z₀ a (fun i => (hfst i).trans hwc)
  have hCw : C * w ≤ u := by nlinarith [mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ w by linarith)]
  have hLL : 1 ≤ L := by rw [h100]; exact one_le_pow₀ hu1
  have hLw1 : 1 ≤ L * w := by nlinarith
  have hl6 : Real.exp ((6 : ℕ) * (C * w / L)) ≤ 1 + (u ^ 50)⁻¹ := small_l hC hw1 hu1 h100 hwu 6 le_rfl
  have hinv : (u ^ 50)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hu23 : u ^ 25 ≤ L * w := by
    calc u ^ 25 ≤ u ^ 100 := pow_le_pow_right₀ hu1 (by norm_num)
      _ = L := h100.symm
      _ ≤ _ := le_mul_of_one_le_right hL0.le hw1
  have hball : ∀ y ∈ nbhd (u ^ 25) (ownCells p.cell), dist y.2 (z₀ (p.fac y.1)) ≤ 2 * (L * w) := by
    rintro y ⟨y', hy', hyy⟩
    have h1 : dist y' (z₀ (p.fac y.1)) ≤ L * w := by rw [← hLw]; exact hD y.1 hy'
    linarith [dist_triangle y.2 y' (z₀ (p.fac y.1))]
  set B : Set (Fin n × Plane) := ownCells p.cell with hB
  set G : Set (Fin n × Plane) := ownCells (fun j => {x | ∃ y ∈ p.cell j, dist x y ≤ u ^ 25}) with hG
  have hBG : nbhd (u ^ 25) B ⊆ G := fun y hy => hy
  have hGB : G ⊆ nbhd (u ^ 25) B := fun y hy => hy
  have hu25 : 0 ≤ u ^ 25 := by positivity
  set P := 49 * (1 + 2 * (L * w)) ^ 2 * ((n₀ : ℝ) + 1) with hPdef
  have hcovG : Cov P (nbhd (u ^ 25) B) := by
    refine ((cov_balls (fun j : Fin n => z₀ (p.fac j)) (2 * (L * w)) (by positivity)).mono ?_ hball)
    rw [Fintype.card_fin]
    have : (n : ℝ) ≤ n₀ := Nat.cast_le.2 hn
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hBn : B ⊆ nbhd (u ^ 25) B := subset_nbhd hu25 B
  have hcovB : Cov P B := hcovG.mono le_rfl hBn
  have hsep : SeparatedBy p.fac (u ^ 33) B := fun y hy y' hy' h h' => h33.trans (names_sep hfit p y hy y' hy' h h')
  have h2533 : 3 * u ^ 25 ≤ u ^ 33 := by
    calc 3 * u ^ 25 ≤ u * u ^ 25 := by gcongr; linarith
      _ = u ^ 26 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
  have h2425 : u ^ 24 ≤ u ^ 25 := pow_le_pow_right₀ hu1 (by norm_num)
  have hsepG : SeparatedBy p.fac (u ^ 24) (nbhd (u ^ 25) B) := sep_nbhd hsep (by linarith)
  have hsep' : ∀ t ≤ u ^ 33, SeparatedBy p.fac t B := fun t ht y hy y' hy' h h' => ht.trans (hsep y hy y' hy' h h')
  have hrd' : rd T C₀ P (u ^ 24) ≤ 1 / 2 := hrd u hu3 P (by rw [zero_mul, Real.exp_zero, one_mul]; exact hP)
  have he24 : e₀ ≤ u ^ 24 := hue.trans (le_self_pow₀ hu1 (by norm_num))
  have hKB : KRead T ω C₀ p.fac P (u ^ 24) B := hread _ _ _ _ _ _ he24 hcovB (hsep' _ (by linarith)) hrd'
  have hKG : KRead T ω C₀ p.fac P (u ^ 24) G := hread _ _ _ _ _ _ he24 hcovG hsepG hrd'
  have hP0 : 0 ≤ P := by positivity
  have hst : St Em (ε / ‖x‖) Y ‖x‖ B x := ⟨occupied_vac ho, hE, le_rfl, by rw [div_mul_cancel₀ _ hq.ne']; exact hreg⟩
  have hεq : 0 ≤ ε / ‖x‖ := by positivity
  -- the product map of `x`, and the vector of the limit theory
  obtain ⟨z, hz⟩ := H2 u hu2 (Fin n) ι p.fac P (ε / ‖x‖) ‖x‖ P (u ^ 24) B x hcovB hP hεq (hsep' _ (by linarith)) hKB hst
  set f := S.Kread ω p.fac B (Em.emb _ x) with hf
  set v := Em.readH p.fac p.cell x with hv
  have hvf : v = Em.back ι f := rfl
  have h1 : ‖Em.emb ι v - S.Kread ω p.fac G (Em.emb _ x)‖ ≤ err c₂ u P (ε / ‖x‖) K₂ * ‖x‖ + 2 * (ε / ‖x‖ * ‖x‖) := by
    have e1 : Em.emb ι v - S.Kread ω p.fac G (Em.emb _ x) = -(f - Em.emb ι (Em.back ι f)) - (S.Kread ω p.fac G (Em.emb _ x) - f) := by rw [hvf]; abel
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      exact (back_min Em f z).trans hz
    · exact (hKB.agree_tail hω hKG (hBn.trans hBG) (Em.emb _ x)).trans (mul_le_mul_of_nonneg_left hst.tail (by norm_num))
  have hst' : St Em (ε / ‖x‖) |Y| ‖x‖ B x := hst.mono le_rfl (le_abs_self _) subset_rfl
  have hsm : SmallL u (2 * (L * w)) (C * w / L) bs := by
    intro b₀ hb₀
    have h1 : ∀ i, |b₀.2 i| ≤ C * w / L := fun i => (hbs b₀ hb₀ i).trans (by gcongr; exact hfst i)
    refine ⟨fun i => (mul_le_mul_of_nonneg_right (h1 i) (by positivity)).trans ?_, h1⟩
    calc C * w / L * (2 * (L * w)) = 2 * C * w * w := by field_simp
      _ ≤ u := hww
  have h2325 : u ^ 23 ≤ u ^ 25 := pow_le_pow_right₀ hu1 (by norm_num)
  have h2225 : ((6 : ℕ) : ℝ) * u ^ 22 ≤ u ^ 25 := by
    calc ((6 : ℕ) : ℝ) * u ^ 22 ≤ u * u ^ 22 := by push_cast; gcongr
      _ = u ^ 23 := by ring
      _ ≤ _ := h2325
  have hres := H u hu0 (Fin n) ι p.fac P (ε / ‖x‖) ‖x‖ (2 * (L * w)) (C * w / L) |Y| _ P (u ^ 24) z₀ bs b τ B G v x hlen.le hcovB hP hεq (by linarith)
    (fun y hy => hball y (nbhd_mono h2225 subset_rfl hy)) hsm (fun i => (hb i).trans ((mul_le_mul_of_nonneg_left (hfst i) (by linarith)).trans hCw))
    (fun i => (hτ i).trans ((mul_le_mul_of_nonneg_left (hfst i) (by linarith)).trans (hCw.trans (le_self_pow₀ hu1 (by norm_num))))) (by positivity) (abs_nonneg _)
    (mul_le_mul_of_nonneg_right (hl6.trans (by linarith)) (abs_nonneg _)) (hsep' _ (by linarith)) ((nbhd_mono h2325 subset_rfl).trans hBG) hKG hst' h1
  have hMv : (HT.map fun i => T.expo (z₀ i) L (a i)) v = fullM T z₀ bs b τ v := by
    refine (hM ι id v).trans ?_
    have e : (bs.map fun b : Fin 2 × (ι → ℝ) => (b.1, fun i => b.2 (id i))) = bs := List.map_id bs
    rw [e]
    rfl
  have hMx := hM (Fin n) p.fac x
  rw [← hMv, ← hMx] at hres
  set v' := (HT.map fun i => T.expo (z₀ i) L (a i)) v with hv'
  set x' := (HT.map fun j => T.expo (z₀ (p.fac j)) L (a (p.fac j))) x with hx'
  have e2 : v' - Em.readH p.fac (fun j => {x | ∃ y ∈ p.cell j, dist x y ≤ u ^ 25}) x' = Em.back ι (Em.emb ι v' - S.Kread ω p.fac G (Em.emb _ x')) := by
    rw [map_sub, back_emb]
    rfl
  rw [e2]
  refine (norm_back_le Em _).trans (hres.trans ?_)
  refine le_trans ?_ (hspl u hu1' P ε ‖x‖ hP0 hP hε hq)
  rw [show err c₂ u P (ε / ‖x‖) K₂ * ‖x‖ + 2 * (ε / ‖x‖ * ‖x‖) + err c' u P (ε / ‖x‖) K * ‖x‖ = (err c₂ u P (ε / ‖x‖) K₂ + 2 * (ε / ‖x‖) + err c' u P (ε / ‖x‖) K) * ‖x‖ by ring]
  refine mul_le_mul_of_nonneg_right ?_ hq.le
  have t1 : err c₂ u P (ε / ‖x‖) K₂ ≤ err c₃ u P (ε / ‖x‖) K₂ := err_anti hu1 hP0 (min_le_right _ _)
  have t3 : err c' u P (ε / ‖x‖) K ≤ err c₃ u P (ε / ‖x‖) K := err_anti hu1 hP0 (min_le_left _ _)
  have t2 : 2 * (ε / ‖x‖) ≤ err c₃ u P (ε / ‖x‖) (2 + 0) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (err_mul (a := 2) (K := 0) hP0 hεq (const_le_exp 2 (by norm_num) u hu1))
    unfold err
    rw [zero_mul, Real.exp_zero, one_mul]
    linarith [mul_nonneg hP0 (Real.exp_pos (-(c₃ * u ^ 10))).le]
  refine (add_le_add ((add_le_add t1 t2).trans (err_add hu1 hP0 hεq hK₂ (by norm_num))) t3).trans (err_add hu1 hP0 hεq (by positivity) hK)

end

end IsingCompleteness.Mot
