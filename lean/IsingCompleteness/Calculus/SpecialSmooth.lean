-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialDiff

/-!
# Motions of smooth vectors in small balls

On a smooth vector in a ball of radius `r` about `z` the boosts about `z` with rapidities of the order `1 / L` do almost nothing, up to `r / L`. So the exponentials `T.expo z L a` and the ordered products of the motions are close to translations.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The integral of the boosts -/

lemma lorGen_bound : ∃ G : ℝ, 0 ≤ G ∧ ∀ β : ℝ × ℝ, ‖lorGen β‖ ≤ G * ‖β‖ := by
  refine ⟨‖lorGen (1, 0)‖ + ‖lorGen (0, 1)‖, by positivity, fun β => ?_⟩
  have e : lorGen β = β.1 • lorGen (1, 0) + β.2 • lorGen (0, 1) := by
    ext <;> simp [lorGen_apply]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_comm ‖lorGen (1, 0)‖, mul_comm ‖lorGen (0, 1)‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le β) (norm_nonneg _)) (mul_le_mul_of_nonneg_right (norm_snd_le β) (norm_nonneg _))

lemma lorJ_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ × ℝ, ‖β‖ ≤ 1 / 3 → ∀ x, ‖lorJ β x - x‖ ≤ C * ‖β‖ * ‖x‖ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (1 / 3)).exists_bound_of_continuousOn lorJ_continuous.continuousOn
  obtain ⟨G, hG, hGb⟩ := lorGen_bound
  have hB : ∀ β : ℝ × ℝ, ‖β‖ ≤ 1 / 3 → ∀ x, ‖lorB β x - x‖ ≤ |M| * G * ‖β‖ * ‖x‖ := fun β hβ x => by
    rw [lorJ_gen]
    have h1 := hM β (by simpa using hβ)
    calc ‖lorJ β (lorGen β x)‖ ≤ ‖lorJ β‖ * ‖lorGen β x‖ := (lorJ β).le_opNorm _
      _ ≤ |M| * (G * ‖β‖ * ‖x‖) := mul_le_mul (h1.trans (le_abs_self M)) ((lorGen β).le_of_opNorm_le (hGb β) x) (norm_nonneg _) (abs_nonneg _)
      _ = _ := by ring
  refine ⟨|M| * G, by positivity, fun β hβ x => ?_⟩
  have hc : Continuous fun s : ℝ => lorB (s • β) := lorB_continuous.comp (by fun_prop)
  have hi : IntervalIntegrable (fun s : ℝ => lorB (s • β)) volume 0 1 := hc.intervalIntegrable _ _
  have e : lorJ β x - x = ∫ s in (0 : ℝ)..1, (lorB (s • β) x - x) := by
    rw [intervalIntegral.integral_sub ((hc.clm_apply continuous_const).intervalIntegrable _ _) intervalIntegrable_const, ← ContinuousLinearMap.intervalIntegral_apply hi]
    simp [lorJ]
  rw [e]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |M| * G * ‖β‖ * ‖x‖) fun s hs => ?_).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hs
  have h2 : ‖s • β‖ ≤ ‖β‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  refine (hB _ (h2.trans hβ) x).trans ?_
  gcongr

/-! ### The motions as products -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

lemma expo_split (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) : T.expo z L a = (T.U (lorJ (L⁻¹ • a.2) a.1)).comp (T.expo z L (0, a.2)) := by
  unfold ScalingLimit.expo
  rw [← T.mot_trans, ← T.mot_comp (.trans _) (poin_expo _ _ _)]
  congr 1
  funext x
  simp [expoMap]

lemma U_cancel (z : Plane) : (T.U (-z.1, -z.2, 0)).comp (T.U (z.1, z.2, 0)) = ContinuousLinearMap.id ℂ T.H := by
  ext v
  rw [ContinuousLinearMap.comp_apply, ← T.U_add]
  have : ((-z.1, -z.2, 0) : Vec3) + (z.1, z.2, 0) = 0 := by ext <;> simp
  rw [this, T.U_zero]

lemma U_cancel' (z : Plane) : (T.U (z.1, z.2, 0)).comp (T.U (-z.1, -z.2, 0)) = ContinuousLinearMap.id ℂ T.H := by
  ext v
  rw [ContinuousLinearMap.comp_apply, ← T.U_add]
  have : ((z.1, z.2, 0) : Vec3) + (-z.1, -z.2, 0) = 0 := by ext <;> simp
  rw [this, T.U_zero]

/-- A product of boosts, seen from the point `z`. -/
lemma conj_prod (z : Plane) (l : List (Fin 2 × ℝ)) :
    (T.U (z.1, z.2, 0)).comp ((l.map fun p => T.boost p.1 p.2).prod.comp (T.U (-z.1, -z.2, 0))) = (l.map fun p => cbst T p.1 z p.2).prod := by
  induction l with
  | nil => exact U_cancel' z
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← ih]
    ext v
    have h : ∀ w, T.U (-z.1, -z.2, 0) (T.U (z.1, z.2, 0) w) = w := fun w => congrArg (fun A => A w) (U_cancel (T := T) z)
    change T.U (z.1, z.2, 0) (T.boost p.1 p.2 _) = T.U (z.1, z.2, 0) (T.boost p.1 p.2 (T.U (-z.1, -z.2, 0) (T.U (z.1, z.2, 0) _)))
    rw [h]; rfl

/-- An exponential without a translation is a product of six boosts about the base point. -/
lemma expo_boosts : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (S : ScalingSequence) (T : ScalingLimit S) (z : Plane) (L : ℝ) (b : ℝ × ℝ), 0 < L → ‖b‖ ≤ c * L →
    ∃ l : List (Fin 2 × ℝ), l.length = 6 ∧ (∀ p ∈ l, |p.2| ≤ C * ‖b‖ / L) ∧ T.expo z L (0, b) = (l.map fun p => cbst T p.1 z p.2).prod := by
  obtain ⟨C, c, j, hC, hc, h⟩ := ScalingLimit.expo_factor
  refine ⟨C, c, hC, hc, fun S T z L b hL hb => ?_⟩
  obtain ⟨a', η, h1, h2, h3⟩ := h S T z L (0, b) hL hb
  have ha : a' = 0 := by
    rw [norm_zero, mul_zero] at h1; exact norm_le_zero_iff.1 h1
  refine ⟨List.ofFn fun i => (j i, η i), by simp, fun p hp => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp; exact h2 i
  · rw [h3, ha, T.U_zero, ContinuousLinearMap.id_comp, ← conj_prod, List.map_ofFn]
    have e : -atZero z = (-z.1, -z.2, 0) := by ext <;> simp [atZero]
    rw [e]; rfl

/-! ### Smooth vectors -/

variable {ι : Type} [Fintype ι] (Em : T.Embedding ω)

/-- `y` is `e^{-H} g` with `‖g‖ ≤ q`, and up to `ε` one can take a function `g` of the spins in the balls of radius `r` about the points `z i`. -/
structure Smooth (z : ι → Plane) (r q ε : ℝ) (y : T.HH ι) : Prop where
  lim : ∃ g : T.HH ι, y = T.stepH ι g ∧ ‖g‖ ≤ q
  loc : ∃ (g : S.KK ω ι) (u : T.HH ι), S.KE ω (balls z fun _ => r) g = g ∧ ‖g‖ ≤ q ∧ Em.emb ι u = KS S ω ι g ∧ ‖y - u‖ ≤ ε

variable {Em}

lemma Smooth.norm_le {z : ι → Plane} {r q ε : ℝ} {y : T.HH ι} (h : Smooth Em z r q ε y) : ‖y‖ ≤ q := by
  obtain ⟨g, rfl, hg⟩ := h.lim
  exact ((T.stepH ι).le_of_opNorm_le (norm_stepH_le ι) g).trans (by rw [one_mul]; exact hg)

lemma Smooth.q_nonneg {z : ι → Plane} {r q ε : ℝ} {y : T.HH ι} (h : Smooth Em z r q ε y) : 0 ≤ q := (norm_nonneg _).trans h.norm_le

lemma Smooth.eps_nonneg {z : ι → Plane} {r q ε : ℝ} {y : T.HH ι} (h : Smooth Em z r q ε y) : 0 ≤ ε := by
  obtain ⟨g, u, -, -, -, h1⟩ := h.loc; exact (norm_nonneg _).trans h1

lemma Smooth.trans_diff {z : ι → Plane} {r q ε : ℝ} {y : T.HH ι} (h : Smooth Em z r q ε y) (i : ι) (t t' : Vec3) : ‖atf T i (T.U t) y - atf T i (T.U t') y‖ ≤ 12 * ‖t - t'‖ * q := by
  obtain ⟨g, rfl, hg⟩ := h.lim
  exact (atf_U_diff' i t t' g).trans (mul_le_mul_of_nonneg_left hg (by positivity))

/-- A product of small changes. -/
lemma atf_prod_diff (i : ι) (z : Plane) (y : T.HH ι) {e : ℝ} (l : List (Fin 2 × ℝ)) (h : ∀ p ∈ l, ‖atf T i (cbst T p.1 z p.2) y - y‖ ≤ e) :
    ‖atf T i (l.map fun p => cbst T p.1 z p.2).prod y - y‖ ≤ l.length * e := by
  induction l with
  | nil =>
    have : (([] : List (Fin 2 × ℝ)).map fun p => cbst T p.1 z p.2).prod = ContinuousLinearMap.id ℂ T.H := rfl
    rw [this, atf_id]; simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons]
    set Q := (l.map fun p => cbst T p.1 z p.2).prod with hQ
    have h1 : atf T i (cbst T p.1 z p.2 * Q) y = atf T i (cbst T p.1 z p.2) (atf T i Q y) := (atf_comp_apply i _ _ y).symm
    have h2 := ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
    rw [h1]
    calc _ = ‖atf T i (cbst T p.1 z p.2) (atf T i Q y - y) + (atf T i (cbst T p.1 z p.2) y - y)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ l.length * e + e := (norm_add_le _ _).trans (add_le_add (by rw [atf_norm i (cbst_norm p.1 z p.2)]; exact h2) (h p List.mem_cons_self))
      _ = _ := by rw [List.length_cons]; push_cast; ring

variable (Em)

/-- **The exponentials are close to translations** on smooth vectors in a small ball about the base point. -/
theorem expo_diff (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (r q ε : ℝ) (y : T.HH ι), Smooth Em z r q ε y → 1 ≤ r → ∀ L ≥ 1, ∀ (i : ι) (a : Vec3 × (ℝ × ℝ)),
    ‖atf T i (T.expo (z i) L a) y - atf T i (T.U a.1) y‖ ≤ C * (q * (‖a.2‖ * (r + ‖a.1‖) / L) + ε) := by
  obtain ⟨C₁, hC₁, h1⟩ := boost_diff Em hIn hω
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := expo_boosts
  obtain ⟨C₃, hC₃, h3⟩ := lorJ_lip
  set c := min c₂ (1 / 3) with hc
  have hc0 : 0 < c := lt_min hc₂ (by norm_num)
  refine ⟨6 * C₁ * C₂ + 12 * C₃ + 12 + 2 / c, by positivity, fun ι _ z r q ε y hy hr L hL i a => ?_⟩
  have hq := hy.q_nonneg
  have hε := hy.eps_nonneg
  have hL0 : 0 < L := by linarith
  have hb0 := norm_nonneg a.2
  have ha0 := norm_nonneg a.1
  set X := q * (‖a.2‖ * (r + ‖a.1‖) / L) with hX
  have hX0 : 0 ≤ X := by positivity
  by_cases hb : ‖a.2‖ ≤ c * L
  · obtain ⟨l, hl, hl2, hl3⟩ := h2 S T (z i) L a.2 hL0 (hb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le))
    have hβ : ‖L⁻¹ • a.2‖ = ‖a.2‖ / L := by rw [norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, inv_mul_eq_div]
    have hβ3 : ‖L⁻¹ • a.2‖ ≤ 1 / 3 := by
      rw [hβ, div_le_iff₀ hL0]; exact hb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0.le)
    have hE : ‖atf T i (T.expo (z i) L (0, a.2)) y - y‖ ≤ 6 * (C₁ * r * (C₂ * ‖a.2‖ / L) * q + 2 * ε) := by
      rw [hl3]
      have h4 := atf_prod_diff i (z i) y (e := C₁ * r * (C₂ * ‖a.2‖ / L) * q + 2 * ε) l fun p hp => ?_
      · rw [hl] at h4; exact_mod_cast h4
      obtain ⟨g, u, hg, hgn, hu, hyu⟩ := hy.loc
      have h5 := h1 ι z r p.1 i p.2 g u hr hg hu
      calc ‖atf T i (cbst T p.1 (z i) p.2) y - y‖ = ‖atf T i (cbst T p.1 (z i) p.2) (y - u) + (atf T i (cbst T p.1 (z i) p.2) u - u) - (y - u)‖ := by rw [map_sub]; congr 1; abel
        _ ≤ ‖y - u‖ + ‖atf T i (cbst T p.1 (z i) p.2) u - u‖ + ‖y - u‖ := by
            refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
            rw [atf_norm i (cbst_norm p.1 (z i) p.2)]
        _ ≤ ε + C₁ * r * |p.2| * ‖g‖ + ε := add_le_add (add_le_add hyu h5) hyu
        _ ≤ ε + C₁ * r * (C₂ * ‖a.2‖ / L) * q + ε := by have := hl2 p hp; gcongr
        _ = _ := by ring
    have hT := hy.trans_diff i (lorJ (L⁻¹ • a.2) a.1) a.1
    have hJ := h3 _ hβ3 a.1
    rw [hβ] at hJ
    have e1 : atf T i (T.expo (z i) L a) y = atf T i (T.U (lorJ (L⁻¹ • a.2) a.1)) (atf T i (T.expo (z i) L (0, a.2)) y) := by rw [atf_comp_apply, ← expo_split]
    have x1 : ‖a.2‖ / L * r * q ≤ X := by
      calc ‖a.2‖ / L * r * q = q * (‖a.2‖ * r / L) := by ring
        _ ≤ X := by rw [hX]; gcongr; linarith
    have x2 : ‖a.2‖ / L * ‖a.1‖ * q ≤ X := by
      calc ‖a.2‖ / L * ‖a.1‖ * q = q * (‖a.2‖ * ‖a.1‖ / L) := by ring
        _ ≤ X := by rw [hX]; gcongr; linarith
    calc _ = ‖atf T i (T.U (lorJ (L⁻¹ • a.2) a.1)) (atf T i (T.expo (z i) L (0, a.2)) y - y) + (atf T i (T.U (lorJ (L⁻¹ • a.2) a.1)) y - atf T i (T.U a.1) y)‖ := by rw [e1, map_sub]; congr 1; abel
      _ ≤ 6 * (C₁ * r * (C₂ * ‖a.2‖ / L) * q + 2 * ε) + 12 * (C₃ * (‖a.2‖ / L) * ‖a.1‖) * q := by
          refine (norm_add_le _ _).trans (add_le_add (by rw [atf_norm i (T.U_norm _)]; exact hE) (hT.trans (by gcongr)))
      _ = 6 * C₁ * C₂ * (‖a.2‖ / L * r * q) + 12 * C₃ * (‖a.2‖ / L * ‖a.1‖ * q) + 12 * ε := by ring
      _ ≤ 6 * C₁ * C₂ * X + 12 * C₃ * X + 12 * ε := by gcongr
      _ ≤ (6 * C₁ * C₂ + 12 * C₃ + 12 + 2 / c) * (X + ε) := by
          have h6 : 0 ≤ 2 / c := by positivity
          have h7 : 0 ≤ 6 * C₁ * C₂ + 12 * C₃ := by positivity
          nlinarith [mul_nonneg h7 hε, mul_nonneg h6 hX0, mul_nonneg h6 hε]
  · have hb' := (not_le.1 hb).le
    have h4 : ‖atf T i (T.expo (z i) L a) y - atf T i (T.U a.1) y‖ ≤ 2 * q := by
      refine (norm_sub_le _ _).trans ?_
      rw [atf_norm i (T.expo_norm (z i) L a), atf_norm i (T.U_norm _)]
      linarith [hy.norm_le]
    have h5 : c * q ≤ X := by
      have h6 : c ≤ ‖a.2‖ * (r + ‖a.1‖) / L := by
        rw [le_div_iff₀ hL0]
        exact hb'.trans (le_mul_of_one_le_right hb0 (by linarith))
      rw [hX, mul_comm c]; exact mul_le_mul_of_nonneg_left h6 hq
    calc _ ≤ 2 * q := h4
      _ = 2 / c * (c * q) := by field_simp
      _ ≤ 2 / c * X := by gcongr
      _ ≤ (6 * C₁ * C₂ + 12 * C₃ + 12 + 2 / c) * (X + ε) := by
          have h7 : 0 ≤ 6 * C₁ * C₂ + 12 * C₃ + 12 := by positivity
          have h8 : 0 ≤ 2 / c := by positivity
          nlinarith [mul_nonneg h7 hX0, mul_nonneg h7 hε, mul_nonneg h8 hε]

/-! ### Ordered products -/

/-- The boosts about the origin as exponentials with the base point `z`. -/
lemma boost_expo (z : Plane) {L : ℝ} (j : Fin 2) (s : ℝ) : T.boost j (s / L) = T.expo z L ((0, 0, (z.1 * (if j = 0 then (s, 0) else (0, s) : ℝ × ℝ).1 + z.2 * (if j = 0 then (s, 0) else (0, s) : ℝ × ℝ).2) / L), if j = 0 then (s, 0) else (0, s)) := by
  have h1 := T.expo_boost 0 L j s
  have h2 := T.expo_base z (-z) L (0, if j = 0 then (s, 0) else (0, s))
  rw [add_neg_cancel, h1] at h2
  have e0 : T.U (atZero 0) = ContinuousLinearMap.id ℂ T.H := by rw [show atZero 0 = 0 from rfl, T.U_zero]
  have e1 : T.U (-atZero 0) = ContinuousLinearMap.id ℂ T.H := by rw [show atZero 0 = 0 from rfl, neg_zero, T.U_zero]
  rw [e0, e1, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h2
  rw [h2]
  congr 2
  ext
  · rfl
  · rfl
  · simp only [Prod.fst_neg, Prod.snd_neg]
    change (0 : ℝ) - _ = _
    ring

/-- The motion of one factor in `T.smallMotion`. -/
noncomputable def small1 (T : ScalingLimit S) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) : T.H →L[ℂ] T.H := (T.U a.1).comp ((T.boost 0 (a.2.1 / L)).comp (T.boost 1 (a.2.2 / L)))

/-- The translation that is close to it at the point `z`. -/
noncomputable def shp (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) : Vec3 := (a.1.1, a.1.2.1, a.1.2.2 + (z.1 * a.2.1 + z.2 * a.2.2) / L)

lemma small1_norm (L : ℝ) (a : Vec3 × (ℝ × ℝ)) (v : T.H) : ‖small1 T L a v‖ = ‖v‖ := by
  unfold small1; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, T.U_norm, T.boost_norm, T.boost_norm]

lemma vec3_norm_le {a b c M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) : ‖((a, b, c) : Vec3)‖ ≤ M := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le ha (max_le hb hc)

set_option maxHeartbeats 1000000 in
-- three comparisons with explicit parameters
/-- **The ordered products are close to translations** on smooth vectors in a small ball about `z`, for `|z| ≤ ϱ L`. -/
theorem small_diff (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (r q ε ϱ : ℝ) (y : T.HH ι), Smooth Em z r q ε y → 1 ≤ r → 1 ≤ ϱ → ∀ L ≥ 1, ∀ (i : ι), ‖z i‖ ≤ ϱ * L → ∀ (a : Vec3 × (ℝ × ℝ)),
    ‖atf T i (small1 T L a) y - atf T i (T.U (shp (z i) L a)) y‖ ≤ C * (q * ((1 + ‖a‖) ^ 4 * (r + ϱ ^ 2) / L) + ε) := by
  obtain ⟨C, hC, h⟩ := expo_diff Em hIn hω
  refine ⟨4 * C + 12, by positivity, fun ι _ z r q ε ϱ y hy hr hϱ L hL i hz a => ?_⟩
  have hq := hy.q_nonneg
  have hε := hy.eps_nonneg
  have hL0 : 0 < L := by linarith
  set n := ‖a‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg a
  obtain ⟨b1, b2⟩ : |a.2.1| ≤ n ∧ |a.2.2| ≤ n := ⟨(norm_fst_le a.2).trans (norm_snd_le a), (norm_snd_le a.2).trans (norm_snd_le a)⟩
  obtain ⟨z1, z2⟩ : |(z i).1| ≤ ϱ * L ∧ |(z i).2| ≤ ϱ * L := ⟨(norm_fst_le _).trans hz, (norm_snd_le _).trans hz⟩
  -- the two boosts
  set t₁ : Vec3 := (0, 0, (z i).1 * a.2.1 / L) with ht₁
  set t₂ : Vec3 := (0, 0, (z i).2 * a.2.2 / L) with ht₂
  set t₁' : Vec3 := ((z i).2 * a.2.2 / L * a.2.1 / L, 0, (z i).1 * a.2.1 / L) with ht₁'
  have e1 : T.boost 0 (a.2.1 / L) = T.expo (z i) L (t₁, (a.2.1, 0)) := by rw [boost_expo (T := T) (z i) 0 a.2.1]; simp [ht₁]
  have e2 : T.boost 1 (a.2.2 / L) = T.expo (z i) L (t₂, (0, a.2.2)) := by rw [boost_expo (T := T) (z i) 1 a.2.2]; simp [ht₂]
  have hdiv : ∀ {x w : ℝ}, |x| ≤ ϱ * L → |w| ≤ n → |x * w / L| ≤ ϱ * n := fun {x w} hx hw => by
    rw [abs_div, abs_mul, abs_of_pos hL0, div_le_iff₀ hL0]
    calc |x| * |w| ≤ (ϱ * L) * n := by gcongr
      _ = _ := by ring
  have hsmall : |(z i).2 * a.2.2 / L * a.2.1 / L| ≤ ϱ * n ^ 2 / L := by
    rw [abs_div, abs_mul, abs_of_pos hL0]
    have := hdiv z2 b2
    refine div_le_div_of_nonneg_right ?_ hL0.le
    calc |(z i).2 * a.2.2 / L| * |a.2.1| ≤ ϱ * n * n := by gcongr
      _ = _ := by ring
  have hsmall' : ϱ * n ^ 2 / L ≤ ϱ * n ^ 2 := div_le_self (by positivity) hL
  have nt₂ : ‖t₂‖ ≤ ϱ * n := vec3_norm_le (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity) (hdiv z2 b2)
  have nt₁' : ‖t₁'‖ ≤ ϱ * n + ϱ * n ^ 2 := vec3_norm_le (by linarith [mul_nonneg (by linarith : 0 ≤ ϱ) hn0]) (by rw [abs_zero]; positivity) (by linarith [hdiv z1 b1, mul_nonneg (by linarith : 0 ≤ ϱ) (sq_nonneg n)])
  -- the first boost after the second translation
  have e3 : (T.boost 0 (a.2.1 / L)).comp (T.U t₂) = (T.U t₂).comp (T.expo (z i) L (t₁', (a.2.1, 0))) := by
    have h1 := T.expo_time (z i) L (-((z i).2 * a.2.2 / L)) (t₁, (a.2.1, 0))
    have h2 : (((t₁, (a.2.1, 0)) : Vec3 × (ℝ × ℝ)).1.1 - -((z i).2 * a.2.2 / L) * ((t₁, (a.2.1, 0)) : Vec3 × (ℝ × ℝ)).2.1 / L, ((t₁, (a.2.1, 0)) : Vec3 × (ℝ × ℝ)).1.2.1 - -((z i).2 * a.2.2 / L) * ((t₁, (a.2.1, 0)) : Vec3 × (ℝ × ℝ)).2.2 / L,
        ((t₁, (a.2.1, 0)) : Vec3 × (ℝ × ℝ)).1.2.2) = t₁' := by
      rw [ht₁, ht₁']; ext <;> simp only <;> ring
    rw [h2] at h1
    rw [← h1, neg_neg, e1]
    ext v
    have h3 : ∀ w, T.U t₂ (T.U (0, 0, -((z i).2 * a.2.2 / L)) w) = w := fun w => by
      rw [← T.U_add]
      have : t₂ + (0, 0, -((z i).2 * a.2.2 / L)) = 0 := by rw [ht₂]; ext <;> simp
      rw [this, T.U_zero]; rfl
    simp only [ContinuousLinearMap.comp_apply]
    rw [h3]
  -- the bounds
  have s2 := h ι z r q ε y hy hr L hL i (t₂, (0, a.2.2))
  have s1 := h ι z r q ε y hy hr L hL i (t₁', (a.2.1, 0))
  have nb1 : ‖((a.2.1, 0) : ℝ × ℝ)‖ ≤ n := by rw [Prod.norm_def]; exact max_le b1 (by rw [norm_zero]; exact hn0)
  have nb2 : ‖((0, a.2.2) : ℝ × ℝ)‖ ≤ n := by rw [Prod.norm_def]; exact max_le (by rw [norm_zero]; exact hn0) b2
  set Q := q * ((1 + n) ^ 4 * (r + ϱ ^ 2) / L) with hQ
  have hϱ2 : ϱ ≤ ϱ ^ 2 := by nlinarith
  have hbig : ∀ {b' t' : ℝ}, 0 ≤ b' → b' ≤ n → t' ≤ ϱ * n + ϱ * n ^ 2 → 0 ≤ t' → q * (b' * (r + t') / L) ≤ Q := fun {b' t'} h0 h1 h2 h3 => by
    rw [hQ]
    have h4 : b' * (r + t') ≤ (1 + n) ^ 4 * (r + ϱ ^ 2) := by
      calc b' * (r + t') ≤ n * (r + (ϱ * n + ϱ * n ^ 2)) := by gcongr
        _ ≤ n * (r + (ϱ ^ 2 * n + ϱ ^ 2 * n ^ 2)) := by gcongr
        _ ≤ (1 + n) ^ 4 * (r + ϱ ^ 2) := by
            have p1 : n ≤ (1 + n) ^ 4 := by nlinarith [sq_nonneg n, sq_nonneg (n ^ 2), mul_nonneg hn0 (sq_nonneg n)]
            have p2 : n * (n + n ^ 2) ≤ (1 + n) ^ 4 := by nlinarith [sq_nonneg n, sq_nonneg (n ^ 2), mul_nonneg hn0 (sq_nonneg n)]
            have p3 := mul_le_mul_of_nonneg_right p1 (by linarith : 0 ≤ r)
            have p4 := mul_le_mul_of_nonneg_right p2 (sq_nonneg ϱ)
            linarith
    gcongr
  have w2 : ‖atf T i (T.boost 1 (a.2.2 / L)) y - atf T i (T.U t₂) y‖ ≤ C * (Q + ε) := by
    rw [e2]; refine s2.trans ?_
    have := hbig (norm_nonneg ((0, a.2.2) : ℝ × ℝ)) nb2 (nt₂.trans (by linarith [mul_nonneg (by linarith : 0 ≤ ϱ) (sq_nonneg n)])) (norm_nonneg t₂)
    gcongr
  have w1 : ‖atf T i (T.expo (z i) L (t₁', (a.2.1, 0))) y - atf T i (T.U t₁') y‖ ≤ C * (Q + ε) := by
    refine s1.trans ?_
    have := hbig (norm_nonneg ((a.2.1, 0) : ℝ × ℝ)) nb1 nt₁' (norm_nonneg t₁')
    gcongr
  have w3 : ‖atf T i (T.U (a.1 + (t₂ + t₁'))) y - atf T i (T.U (shp (z i) L a)) y‖ ≤ 12 * Q := by
    refine (hy.trans_diff i _ _).trans ?_
    have h5 : a.1 + (t₂ + t₁') - shp (z i) L a = ((z i).2 * a.2.2 / L * a.2.1 / L, 0, 0) := by
      rw [ht₂, ht₁']; unfold shp; ext <;> simp <;> ring
    have h6 : ‖a.1 + (t₂ + t₁') - shp (z i) L a‖ ≤ ϱ * n ^ 2 / L := by
      rw [h5]; exact vec3_norm_le hsmall (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)
    have h7 : ϱ * n ^ 2 ≤ (1 + n) ^ 4 * (r + ϱ ^ 2) := by
      have p1 : n ^ 2 ≤ (1 + n) ^ 4 := by nlinarith [sq_nonneg n, sq_nonneg (n ^ 2), mul_nonneg hn0 (sq_nonneg n)]
      calc ϱ * n ^ 2 ≤ (r + ϱ ^ 2) * (1 + n) ^ 4 := by gcongr; linarith
        _ = _ := by ring
    calc 12 * ‖a.1 + (t₂ + t₁') - shp (z i) L a‖ * q ≤ 12 * ((1 + n) ^ 4 * (r + ϱ ^ 2) / L) * q := by gcongr; exact h6.trans (by gcongr)
      _ = 12 * Q := by rw [hQ]; ring
  -- together
  have e4 : atf T i (small1 T L a) y = atf T i (T.U a.1) (atf T i (T.boost 0 (a.2.1 / L)) (atf T i (T.boost 1 (a.2.2 / L)) y)) := by
    rw [atf_comp_apply, atf_comp_apply]; rfl
  have e5 : atf T i (T.U a.1) (atf T i (T.boost 0 (a.2.1 / L)) (atf T i (T.U t₂) y)) = atf T i (T.U a.1) (atf T i (T.U t₂) (atf T i (T.expo (z i) L (t₁', (a.2.1, 0))) y)) := by
    rw [atf_comp_apply i (T.boost 0 (a.2.1 / L)), e3, ← atf_comp_apply]
  have e6 : atf T i (T.U a.1) (atf T i (T.U t₂) (atf T i (T.U t₁') y)) = atf T i (T.U (a.1 + (t₂ + t₁'))) y := by
    rw [atf_comp_apply, atf_comp_apply]
    congr 2
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    rw [← T.U_add, ← T.U_add, add_assoc]
  have hUn : ∀ (t : Vec3) (x : T.HH ι), ‖atf T i (T.U t) x‖ = ‖x‖ := fun t x => atf_norm i (T.U_norm t) x
  have hBn : ∀ (x : T.HH ι), ‖atf T i (T.boost 0 (a.2.1 / L)) x‖ = ‖x‖ := fun x => atf_norm i (T.boost_norm 0 _) x
  have hQ0 : 0 ≤ Q := by positivity
  calc _ = ‖atf T i (T.U a.1) (atf T i (T.boost 0 (a.2.1 / L)) (atf T i (T.boost 1 (a.2.2 / L)) y - atf T i (T.U t₂) y)) +
        atf T i (T.U a.1) (atf T i (T.U t₂) (atf T i (T.expo (z i) L (t₁', (a.2.1, 0))) y - atf T i (T.U t₁') y)) +
          (atf T i (T.U (a.1 + (t₂ + t₁'))) y - atf T i (T.U (shp (z i) L a)) y)‖ := by
        rw [e4]; simp only [map_sub]; rw [e5, e6]; congr 1; abel
    _ ≤ C * (Q + ε) + C * (Q + ε) + 12 * Q := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) w3)
        · rw [hUn, hBn]; exact w2
        · rw [hUn, hUn]; exact w1
    _ ≤ (4 * C + 12) * (Q + ε) := by nlinarith [mul_nonneg hC.le hQ0, mul_nonneg hC.le hε]

end

end IsingCompleteness.Spc
