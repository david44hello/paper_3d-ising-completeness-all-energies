-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionChain
public import IsingCompleteness.Calculus.FrameDefs

/-!
# The exponential motions keep states localized and commute with the product maps

The statement `expo_state` of `Calculus/Frame.lean`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-! ### Several boosts -/

/-- Boosts about the points `z` after each other; the last one of the list acts first. -/
noncomputable def boostL (T : ScalingLimit S) {ι : Type} [Fintype ι] (z : ι → Plane) : List (Fin 2 × (ι → ℝ)) → T.HH ι → T.HH ι
  | [], v => v
  | b :: bs, v => T.boostH b.1 z b.2 (boostL T z bs v)

theorem boostL_eq {ι : Type} [Fintype ι] (z : ι → Plane) (bs : List (Fin 2 × (ι → ℝ))) (v : T.HH ι) :
    boostL T z bs v = HT.map (fun i => (T.U ((z i).1, (z i).2, 0)).comp (((bs.map fun b => T.boost b.1 (b.2 i)).prod).comp (T.U (-(z i).1, -(z i).2, 0)))) v := by
  have h0 : ∀ i : ι, ((-(z i).1, -(z i).2, 0) + ((z i).1, (z i).2, 0) : Vec3) = 0 := fun i => by ext <;> simp
  have h0' : ∀ i : ι, (((z i).1, (z i).2, 0) + (-(z i).1, -(z i).2, 0) : Vec3) = 0 := fun i => by ext <;> simp
  induction bs with
  | nil =>
    have e : HT.map (fun i : ι => (T.U ((z i).1, (z i).2, 0)).comp ((((([] : List (Fin 2 × (ι → ℝ))).map fun b => T.boost b.1 (b.2 i)).prod)).comp (T.U (-(z i).1, -(z i).2, 0)))) = ContinuousLinearMap.id ℂ (T.HH ι) := by
      refine Eq.trans (congrArg HT.map (funext fun i => ?_)) HT.map_id
      ext x
      simp only [List.map_nil, List.prod_nil, ContinuousLinearMap.comp_apply]
      change T.U ((z i).1, (z i).2, 0) (T.U (-(z i).1, -(z i).2, 0) x) = x
      rw [← T.U_add, h0' i, T.U_zero]
      rfl
    rw [e]
    rfl
  | cons b bs ih =>
    change T.boostH b.1 z b.2 (boostL T z bs v) = _
    rw [ih]
    have e : (T.boostH b.1 z b.2).comp (HT.map fun i => (T.U ((z i).1, (z i).2, 0)).comp (((bs.map fun b => T.boost b.1 (b.2 i)).prod).comp (T.U (-(z i).1, -(z i).2, 0)))) =
        HT.map fun i => (T.U ((z i).1, (z i).2, 0)).comp ((((b :: bs).map fun b => T.boost b.1 (b.2 i)).prod).comp (T.U (-(z i).1, -(z i).2, 0))) := by
      refine (HT.map_comp _ _).trans (congrArg HT.map (funext fun i => ?_))
      ext x
      rw [List.map_cons, List.prod_cons]
      simp only [ContinuousLinearMap.comp_apply]
      rw [← T.U_add (-(z i).1, -(z i).2, 0), h0 i, T.U_zero]
      rfl
    exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) e

/-- The boosts have the size `u / r` and rapidities at most `l`. -/
def SmallL {ι : Type} (u r l : ℝ) (bs : List (Fin 2 × (ι → ℝ))) : Prop := ∀ b ∈ bs, (∀ i, |b.2 i| * r ≤ u) ∧ ∀ i, |b.2 i| ≤ l

/-- **Several boosts of a localized state.** -/
theorem boostL_u (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n : ℕ) : ∃ K c u₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 1 ≤ u₀ ∧
    ∀ m ≤ n, ∀ u ≥ u₀, ∀ (ι : Type) [Fintype ι] (P ε q r l Y' : ℝ) (z : ι → Plane) (bs : List (Fin 2 × (ι → ℝ))) (A : Set (ι × Plane)) (v : T.HH ι), bs.length ≤ m → Cov P A → 0 ≤ ε → 1 ≤ r → nbhd (n * u ^ 22) A ⊆ balls z (fun _ => r) →
      SmallL u r l bs → 0 ≤ l → 0 ≤ Y' → Real.exp (n * l) * Y' ≤ Y → St Em ε Y' q A v → St Em (err c u P ε K) (Real.exp (m * l) * Y') q (nbhd (m * u ^ 22) A) (boostL T z bs v) := by
  obtain ⟨K₀, c, u₀, hK₀, hc, hu₀, H⟩ := boost_u (Em := Em) hIn hω Y
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (49 * (1 + n) ^ 2) (by positivity) 44
  have key : ∀ m : ℕ, m ≤ n → ∃ K : ℝ, 0 ≤ K ∧ K ≤ m * (K₀ + K₁ + 1) ∧ ∀ u ≥ u₀, ∀ (ι : Type) [Fintype ι] (P ε q r l Y' : ℝ) (z : ι → Plane) (bs : List (Fin 2 × (ι → ℝ))) (A : Set (ι × Plane)) (v : T.HH ι), bs.length ≤ m → Cov P A → 0 ≤ ε → 1 ≤ r →
      nbhd (n * u ^ 22) A ⊆ balls z (fun _ => r) → SmallL u r l bs → 0 ≤ l → 0 ≤ Y' → Real.exp (n * l) * Y' ≤ Y → St Em ε Y' q A v → St Em (err c u P ε K) (Real.exp (m * l) * Y') q (nbhd (m * u ^ 22) A) (boostL T z bs v) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, le_rfl, by simp, fun u hu ι _ P ε q r l Y' z bs A v hbs hA hε _ _ _ _ _ _ hv => ?_⟩
      have hbs0 : bs = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hbs)
      subst hbs0
      have hu1 : 1 ≤ u := hu₀.trans hu
      have hP0 : 0 ≤ P := zero_le_one.trans hA.1
      refine hv.mono ?_ (by simp) (subset_nbhd (by simp) A)
      unfold err
      rw [zero_mul, Real.exp_zero, one_mul]
      linarith [mul_nonneg hP0 (Real.exp_pos (-(c * u ^ 10))).le]
    | succ m ih =>
      intro hm
      obtain ⟨K, hK, hKm, ih⟩ := ih (Nat.le_of_succ_le hm)
      refine ⟨K₀ + K + K₁ + 1, by positivity, by push_cast; linarith, fun u hu ι _ P ε q r l Y' z bs A v hbs hA hε hr hball hsm hl hY0 hY' hv => ?_⟩
      have hu1 : 1 ≤ u := hu₀.trans hu
      have hP0 : 0 ≤ P := zero_le_one.trans hA.1
      have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hu22 : 0 ≤ u ^ 22 := by positivity
      cases bs with
      | nil =>
        have h0 := ih u hu ι P ε q r l Y' z [] A v (by simp) hA hε hr hball hsm hl hY0 hY' hv
        refine h0.mono (err_mono (by linarith) hP0 hε (by linarith)) ?_ (nbhd_mono ?_ subset_rfl)
        · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hY0
          push_cast; nlinarith
        · push_cast; nlinarith
      | cons b bs =>
        have hsm' : SmallL u r l bs := fun b' hb' => hsm b' (List.mem_cons_of_mem _ hb')
        have h0 := ih u hu ι P ε q r l Y' z bs A v (by simpa using hbs) hA hε hr hball hsm' hl hY0 hY' hv
        set P₁ := 49 * (1 + m * u ^ 22) ^ 2 * P with hP₁
        have hP₁le : P₁ ≤ Real.exp (K₁ * u) * P := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (h1 u hu1)) hP0
          have h2 : 1 + m * u ^ 22 ≤ (1 + n) * u ^ 22 := by nlinarith [one_le_pow₀ hu1 (n := 22)]
          calc 49 * (1 + m * u ^ 22) ^ 2 ≤ 49 * ((1 + n) * u ^ 22) ^ 2 := by gcongr
            _ = _ := by ring
        have hb := hsm b List.mem_cons_self
        have h2 := H u hu ι P₁ _ q r l _ b.1 z b.2 (nbhd (m * u ^ 22) A) _ (hA.nbhd _ (by positivity)) (err_nonneg (K := K) (c := c) (u := u) hP0 hε) hr
          (((nbhd_nbhd _ _ A).trans (nbhd_mono (by nlinarith) subset_rfl)).trans hball) hb.1 hb.2 hl (by positivity) ?_ h0
        · refine h2.mono (err_nest hu1 hP0 (by positivity) hε hK hK₀ hK₁ hP₁le) (le_of_eq ?_) ((nbhd_nbhd _ _ A).trans (nbhd_mono (by push_cast; linarith) subset_rfl))
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          push_cast; ring
        · rw [← mul_assoc, ← Real.exp_add]
          refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hY0) hY'
          nlinarith
  refine ⟨n * (K₀ + K₁ + 1), c, u₀, by positivity, hc, hu₀, fun m hm u hu ι _ P ε q r l Y' z bs A v hbs hA hε hr hball hsm hl hY0 hY' hv => ?_⟩
  obtain ⟨K, hK, hKm, h⟩ := key m hm
  refine (h u hu ι P ε q r l Y' z bs A v hbs hA hε hr hball hsm hl hY0 hY' hv).mono (err_mono (by linarith [hu₀.trans hu]) (zero_le_one.trans hA.1) hε (hKm.trans ?_)) le_rfl subset_rfl
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) (by positivity)

theorem err_anti {c c' u P ε K : ℝ} (hu : 1 ≤ u) (hP : 0 ≤ P) (h : c' ≤ c) : err c u P ε K ≤ err c' u P ε K := by
  unfold err
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h ?_))) hP)) (Real.exp_pos _).le
  positivity

/-- Two errors together. -/
theorem err_add {c u P ε K K' : ℝ} (hu : 1 ≤ u) (hP : 0 ≤ P) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hK' : 0 ≤ K') : err c u P ε K + err c u P ε K' ≤ err c u P ε (K + K' + 1) := by
  have h0 : 0 ≤ ε + P * Real.exp (-(c * u ^ 10)) := by positivity
  have h1 : 1 ≤ Real.exp (K * u) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ Real.exp (K' * u) := Real.one_le_exp (by positivity)
  have h3 : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  unfold err
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ h0
  rw [show (K + K' + 1) * u = K * u + K' * u + u by ring, Real.exp_add, Real.exp_add]
  have h4 : Real.exp (K * u) + Real.exp (K' * u) ≤ Real.exp (K * u) * Real.exp (K' * u) * 2 := by nlinarith
  exact h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

set_option maxHeartbeats 800000 in
-- one long induction with many constants
/-- **Several boosts and the product map.** -/
theorem pair_boostL_u (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {C₀ e₀ : ℝ} (hC₀ : 0 < C₀) (hread : Reads T ω C₀ e₀) (Y : ℝ) (n : ℕ) : ∃ K c u₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 1 ≤ u₀ ∧
    ∀ u ≥ u₀, ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (P ε q r l Y' e P' D' : ℝ) (z : κ → Plane) (bs : List (Fin 2 × (κ → ℝ))) (B G : Set (ν × Plane)) (v : T.HH κ) (x : T.HH ν), bs.length ≤ n → Cov P B → P ≤ Real.exp (u ^ 2) → 0 ≤ ε → 1 ≤ r →
      nbhd (n * u ^ 22) B ⊆ liftReg β (balls z fun _ => r) → SmallL u r l bs → 0 ≤ l → 0 ≤ Y' → Real.exp (n * l) * Y' ≤ Y → SeparatedBy β (u ^ 24) B → nbhd (n * u ^ 22) B ⊆ G → KRead T ω C₀ β P' D' G → St Em ε Y' q B x →
      ‖Em.emb κ v - S.Kread ω β G (Em.emb ν x)‖ ≤ e →
        ‖Em.emb κ (boostL T z bs v) - S.Kread ω β G (Em.emb ν (boostL T (fun i => z (β i)) (bs.map fun b => (b.1, fun i => b.2 (β i))) x))‖ ≤ e + err c u P ε K * q := by
  obtain ⟨K₀, c, u₀, hK₀, hc, hu₀, H⟩ := pair_boost_u (Em := Em) hIn hω hC₀ hread Y
  obtain ⟨Ks, cs, us, hKs, hcs, hus, Hs⟩ := boostL_u (Em := Em) hIn hω Y n
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (49 * (1 + n) ^ 2) (by positivity) 44
  set c₂ := min c cs with hc₂
  set U := max (max u₀ us) (max (K₁ + 2) (2 * n + 1)) with hU
  have key : ∀ m : ℕ, m ≤ n → ∃ K : ℝ, 0 ≤ K ∧ ∀ u ≥ U, ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (P ε q r l Y' e P' D' : ℝ) (z : κ → Plane) (bs : List (Fin 2 × (κ → ℝ))) (B G : Set (ν × Plane)) (v : T.HH κ) (x : T.HH ν), bs.length ≤ m → Cov P B →
      P ≤ Real.exp (u ^ 2) → 0 ≤ ε → 1 ≤ r → nbhd (n * u ^ 22) B ⊆ liftReg β (balls z fun _ => r) → SmallL u r l bs → 0 ≤ l → 0 ≤ Y' → Real.exp (n * l) * Y' ≤ Y → SeparatedBy β (u ^ 24) B → nbhd (n * u ^ 22) B ⊆ G → KRead T ω C₀ β P' D' G → St Em ε Y' q B x →
      ‖Em.emb κ v - S.Kread ω β G (Em.emb ν x)‖ ≤ e →
        ‖Em.emb κ (boostL T z bs v) - S.Kread ω β G (Em.emb ν (boostL T (fun i => z (β i)) (bs.map fun b => (b.1, fun i => b.2 (β i))) x))‖ ≤ e + err c₂ u P ε K * q := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, le_rfl, fun u hu ν κ _ _ β P ε q r l Y' e P' D' z bs B G v x hbs hB _ hε _ _ _ _ _ _ _ _ _ hx hv => ?_⟩
      have hbs0 : bs = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hbs)
      subst hbs0
      exact hv.trans (le_add_of_nonneg_right (mul_nonneg (err_nonneg (zero_le_one.trans hB.1) hε) hx.q_nonneg))
    | succ m ih =>
      intro hm
      obtain ⟨K, hK, ih⟩ := ih (Nat.le_of_succ_le hm)
      refine ⟨K + (K₀ + Ks + K₁ + 1) + 1, by positivity, fun u hu ν κ _ _ β P ε q r l Y' e P' D' z bs B G v x hbs hB hPu hε hr hball hsm hl hY0 hY' hsep hG hKG hx hv => ?_⟩
      have hu0 : u₀ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
      have hus' : us ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
      have huK : K₁ + 2 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
      have hun : 2 * n + 1 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
      have hu1 : 1 ≤ u := hu₀.trans hu0
      have hP0 : 0 ≤ P := zero_le_one.trans hB.1
      have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hq := hx.q_nonneg
      have hu22 : 0 ≤ u ^ 22 := by positivity
      cases bs with
      | nil =>
        have h0 := ih u hu ν κ β P ε q r l Y' e P' D' z [] B G v x (by simp) hB hPu hε hr hball hsm hl hY0 hY' hsep hG hKG hx hv
        exact h0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (err_mono (by linarith) hP0 hε (by linarith)) hq))
      | cons b bs =>
        have hsm' : SmallL u r l bs := fun b' hb' => hsm b' (List.mem_cons_of_mem _ hb')
        have hlen : bs.length ≤ m := by simpa using hbs
        have h0 := ih u hu ν κ β P ε q r l Y' e P' D' z bs B G v x hlen hB hPu hε hr hball hsm' hl hY0 hY' hsep hG hKG hx hv
        -- the state after the first boosts, on a region that grows by `n - 1` steps
        set bs' : List (Fin 2 × (ν → ℝ)) := bs.map fun b => (b.1, fun i => b.2 (β i)) with hbs'
        have hsmβ : SmallL u r l bs' := by
          intro b' hb'
          obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb'
          exact ⟨fun i => (hsm' b₀ hb₀).1 (β i), fun i => (hsm' b₀ hb₀).2 (β i)⟩
        have hst : St Em (err c₂ u P ε Ks) (Real.exp (m * l) * Y') q (nbhd (m * u ^ 22) B) (boostL T (fun i => z (β i)) bs' x) :=
          (Hs m (Nat.le_of_succ_le hm) u hus' ν P ε q r l Y' (fun i => z (β i)) bs' B x (by rw [hbs', List.length_map]; exact hlen) hB hε hr hball hsmβ hl hY0 hY' hx).mono (err_anti hu1 hP0 (min_le_right _ _)) le_rfl subset_rfl
        set P₁ := 49 * (1 + m * u ^ 22) ^ 2 * P with hP₁
        have hP₁le : P₁ ≤ Real.exp (K₁ * u) * P := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (h1 u hu1)) hP0
          have h2 : 1 + m * u ^ 22 ≤ (1 + n) * u ^ 22 := by nlinarith [one_le_pow₀ hu1 (n := 22)]
          calc 49 * (1 + m * u ^ 22) ^ 2 ≤ 49 * ((1 + n) * u ^ 22) ^ 2 := by gcongr
            _ = _ := by ring
        have hP₁3 : P₁ ≤ Real.exp (u ^ 3) := by
          calc P₁ ≤ Real.exp (K₁ * u) * Real.exp (u ^ 2) := hP₁le.trans (by gcongr)
            _ = Real.exp (K₁ * u + u ^ 2) := (Real.exp_add _ _).symm
            _ ≤ _ := by
              refine Real.exp_le_exp.2 ?_
              have e1 : u ≤ u ^ 2 := le_self_pow₀ hu1 (by norm_num)
              calc K₁ * u + u ^ 2 ≤ K₁ * u ^ 2 + u ^ 2 := by gcongr
                _ = (K₁ + 1) * u ^ 2 := by ring
                _ ≤ u * u ^ 2 := by gcongr; linarith
                _ = _ := by ring
        have hu23 : u ^ 23 + 2 * (m * u ^ 22) ≤ u ^ 24 := by
          have e1 : 2 * (m : ℝ) ≤ u := by linarith
          have e2 : 2 ≤ u := by linarith
          have e3 : 0 ≤ u ^ 23 := by positivity
          calc u ^ 23 + 2 * (m * u ^ 22) = u ^ 23 + (2 * m) * u ^ 22 := by ring
            _ ≤ u ^ 23 + u * u ^ 22 := by gcongr
            _ = 2 * u ^ 23 := by ring
            _ ≤ u * u ^ 23 := by gcongr
            _ = _ := by ring
        have hsub : nbhd (u ^ 22) (nbhd (m * u ^ 22) B) ⊆ nbhd (n * u ^ 22) B := (nbhd_nbhd _ _ B).trans (nbhd_mono (by nlinarith) subset_rfl)
        have hb := hsm b List.mem_cons_self
        have hY1 : Real.exp l * (Real.exp (m * l) * Y') ≤ Y := by
          rw [← mul_assoc, ← Real.exp_add]
          refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hY0) hY'
          nlinarith
        have h2 := H u hu0 ν κ β P₁ _ q r l _ _ P' D' b.1 z b.2 (nbhd (m * u ^ 22) B) G _ _ (hB.nbhd _ (by positivity)) hP₁3 (err_nonneg (K := Ks) (c := c₂) (u := u) hP0 hε) hr (hsub.trans hball)
          hb.1 hb.2 hl (by positivity) hY1 (sep_nbhd hsep hu23) (hsub.trans hG) hKG hst h0
        refine h2.trans ?_
        rw [add_assoc, ← add_mul]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hq)
        have h3 : err c u P₁ (err c₂ u P ε Ks) K₀ ≤ err c₂ u P ε (K₀ + Ks + K₁ + 1) :=
          (err_anti hu1 (by positivity) (min_le_left _ _)).trans (err_nest hu1 hP0 (by positivity) hε hKs hK₀ hK₁ hP₁le)
        exact (add_le_add le_rfl h3).trans (err_add hu1 hP0 hε hK (by positivity))
  obtain ⟨K, hK, h⟩ := key n le_rfl
  exact ⟨K, c₂, U, hK, lt_min hc hcs, hu₀.trans ((le_max_left _ _).trans (le_max_left _ _)), h⟩

end

end IsingCompleteness.Mot
