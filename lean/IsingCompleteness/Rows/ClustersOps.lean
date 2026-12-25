-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersMat
public import IsingCompleteness.Rows.ClustersFun

/-!
# Clusters: products of differences of conditional expectations
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

/-! ### Differences of two conditional expectations -/

section diff
variable (S : ScalingSequence) (k : ℕ) {ι : Type} [Fintype ι]

/-- `E_U - E_L`. -/
noncomputable def Df (U L : Set (ι × Plane)) : S.L2 ι k →L[ℂ] S.L2 ι k := S.EB k U - S.EB k L

variable {S k}

theorem Df_ap (U L : Set (ι × Plane)) (f : S.L2 ι k) : Df S k U L f = S.EB k U f - S.EB k L f := rfl

theorem Df_norm_le {U L : Set (ι × Plane)} (h : L ⊆ U) (f : S.L2 ι k) : ‖Df S k U L f‖ ≤ ‖f‖ := by
  have e : Df S k U L f = S.EB k U f - S.EB k L (S.EB k U f) := by rw [Df_ap, EB_mono' S k h]
  rw [e]
  exact (EB_sub_norm_le S k L _).trans (EB_apply_norm_le S k U f)

theorem Df_inner (U L : Set (ι × Plane)) (f g : S.L2 ι k) : ⟪Df S k U L f, g⟫_ℂ = ⟪f, Df S k U L g⟫_ℂ := by
  rw [Df_ap, Df_ap, inner_sub_left, inner_sub_right, EB_inner, EB_inner]

theorem Df_range {U L M : Set (ι × Plane)} (h : L ⊆ U) (hU : U ⊆ M) (f : S.L2 ι k) : S.EB k M (Df S k U L f) = Df S k U L f := by
  rw [Df_ap, map_sub, EB_mono S k hU, EB_mono S k (h.trans hU)]

/-- A vector that is close to a vector over `A` is close to its conditional expectation. -/
theorem near_of_fix (A : Set (ι × Plane)) {u z : S.L2 ι k} (hz : S.EB k A z = z) : ‖u - S.EB k A u‖ ≤ ‖u - z‖ := by
  have e : u - S.EB k A u = (u - z) - S.EB k A (u - z) := by rw [map_sub, hz]; abel
  rw [e]; exact EB_sub_norm_le S k A _

/-- Locality inside the region `M`, at the distance `s` and with the error `κ`. -/
def QlOn (S : ScalingSequence) (k : ℕ) (M : Set (ι × Plane)) (s κ : ℝ) : Prop :=
  ∀ A ⊆ M, ∀ X X' : Set (ι × Plane), X' ⊆ X → (∀ x ∈ X, x ∉ X' → ∀ y, (x.1, y) ∈ A → s ≤ dist x.2 y) →
    ∀ f : S.L2 ι k, S.EB k A f = f → ‖S.EB k X f - S.EB k X' f‖ ≤ κ * ‖f‖

variable {M : Set (ι × Plane)} {s κ : ℝ}

/-- `A'` contains the points of `M` at distance less than `s` from `A`. -/
def Grow (M : Set (ι × Plane)) (s : ℝ) (A A' : Set (ι × Plane)) : Prop := ∀ x ∈ M, ∀ y, (x.1, y) ∈ A → dist x.2 y < s → x ∈ A'

theorem QlOn.cut (h : QlOn S k M s κ) {A A' X : Set (ι × Plane)} (hA : A ⊆ M) (hX : X ⊆ M) (hg : Grow M s A A') {f : S.L2 ι k}
    (hf : S.EB k A f = f) : ‖S.EB k X f - S.EB k (X ∩ A') f‖ ≤ κ * ‖f‖ :=
  h A hA X (X ∩ A') Set.inter_subset_left (fun x hx hx' y hy => by
    by_contra hc
    exact hx' ⟨hx, hg x (hX hx) y hy (not_le.1 hc)⟩) f hf

theorem Df_loc (h : QlOn S k M s κ) (hκ : 0 ≤ κ) {A A' U L : Set (ι × Plane)} (hA : A ⊆ M) (hU : U ⊆ M) (hL : L ⊆ U) (hg : Grow M s A A')
    {y : S.L2 ι k} {ω : ℝ} (hy : ‖y - S.EB k A y‖ ≤ ω) : ‖Df S k U L y - S.EB k A' (Df S k U L y)‖ ≤ ω + 2 * κ * ‖y‖ := by
  set z := S.EB k A y with hz
  have hz1 : S.EB k A z = z := EB_idem S k A y
  have hz2 : ‖z‖ ≤ ‖y‖ := EB_apply_norm_le S k A y
  set z₀ := S.EB k (U ∩ A') z - S.EB k (L ∩ A') z with hz₀
  have hfix : S.EB k A' z₀ = z₀ := by rw [hz₀, map_sub, EB_mono S k Set.inter_subset_right, EB_mono S k Set.inter_subset_right]
  refine (near_of_fix A' hfix).trans ?_
  have e : Df S k U L y - z₀ = Df S k U L (y - z) + ((S.EB k U z - S.EB k (U ∩ A') z) - (S.EB k L z - S.EB k (L ∩ A') z)) := by
    rw [map_sub, Df_ap, Df_ap, hz₀]; abel
  rw [e]
  have a1 := (Df_norm_le hL (y - z)).trans hy
  have a2 := h.cut hA hU hg hz1
  have a3 := h.cut hA (hL.trans hU) hg hz1
  have a4 : κ * ‖z‖ ≤ κ * ‖y‖ := mul_le_mul_of_nonneg_left hz2 hκ
  calc _ ≤ ‖Df S k U L (y - z)‖ + (‖S.EB k U z - S.EB k (U ∩ A') z‖ + ‖S.EB k L z - S.EB k (L ∩ A') z‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ _ := by linarith

end diff

/-! ### Products along a list -/

section lists
variable {S : ScalingSequence} {k : ℕ} {ι : Type} [Fintype ι] {J : Type} {M : Set (ι × Plane)} {s κ : ℝ} {U L : J → Set (ι × Plane)}

theorem prod_norm_le (hL : ∀ j, L j ⊆ U j) (l : List J) (u : S.L2 ι k) : ‖(l.map fun j => Df S k (U j) (L j)).prod u‖ ≤ ‖u‖ := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (Df_norm_le (hL j) _).trans ih

theorem prod_inner (l : List J) (u w : S.L2 ι k) :
    ⟪(l.map fun j => Df S k (U j) (L j)).prod u, w⟫_ℂ = ⟪u, (l.reverse.map fun j => Df S k (U j) (L j)).prod w⟫_ℂ := by
  induction l generalizing w with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append]
    change ⟪Df S k (U j) (L j) ((l.map fun j => Df S k (U j) (L j)).prod u), w⟫_ℂ = _
    rw [Df_inner, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl

theorem prod_range (hL : ∀ j, L j ⊆ U j) (hU : ∀ j, U j ⊆ M) {l : List J} (hl : l ≠ []) (u : S.L2 ι k) :
    S.EB k M ((l.map fun j => Df S k (U j) (L j)).prod u) = (l.map fun j => Df S k (U j) (L j)).prod u := by
  cases l with
  | nil => exact absurd rfl hl
  | cons j l =>
    rw [List.map_cons, List.prod_cons]
    exact Df_range (hL j) (hU j) _

theorem prod_loc (h : QlOn S k M s κ) (hκ : 0 ≤ κ) (hL : ∀ j, L j ⊆ U j) (hU : ∀ j, U j ⊆ M) {Y : ℕ → Set (ι × Plane)} (hY : ∀ n, Y n ⊆ M)
    (hg : ∀ n, Grow M s (Y n) (Y (n + 1))) {u : S.L2 ι k} (hu : S.EB k (Y 0) u = u) (l : List J) :
    ‖(l.map fun j => Df S k (U j) (L j)).prod u - S.EB k (Y l.length) ((l.map fun j => Df S k (U j) (L j)).prod u)‖ ≤ l.length * (2 * κ * ‖u‖) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero, zero_mul]
    change ‖u - S.EB k (Y 0) u‖ ≤ 0
    rw [hu, sub_self, norm_zero]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine (Df_loc h hκ (hY _) (hU j) (hL j) (hg _) ih).trans ?_
    have h1 : κ * ‖(l.map fun j => Df S k (U j) (L j)).prod u‖ ≤ κ * ‖u‖ := mul_le_mul_of_nonneg_left (prod_norm_le hL l u) hκ
    push_cast
    linarith

/-- The factor `1 - E_{Cᶜ}` may be replaced by the difference `E_M - E_{M \ C}`. -/
theorem prod_replace (h : QlOn S k M s κ) (hκ : 0 ≤ κ) (C : J → Set (ι × Plane)) {B : ℕ → Set (ι × Plane)} {q : ℕ} (hB : ∀ n, B n ⊆ M)
    (hg : ∀ n, Grow M s (B n) (B (n + 1))) (hin : ∀ n < q, ∀ x : ι × Plane, ∀ y, (x.1, y) ∈ B n → dist x.2 y < s → x ∈ M) {g : S.L2 ι k}
    (hg0 : S.EB k (B 0) g = g) (l : List J) (hl : l.length ≤ q) :
    ‖(l.map fun j => 1 - S.EB k (C j)ᶜ).prod g - (l.map fun j => Df S k M (M \ C j)).prod g‖ ≤ 2 * (l.length : ℝ) ^ 2 * (κ * ‖g‖) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hl' : l.length < q := by rw [List.length_cons] at hl; omega
    have ih' := ih hl'.le
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons]
    set a := (l.map fun j => 1 - S.EB k (C j)ᶜ).prod g with ha
    set b := (l.map fun j => Df S k M (M \ C j)).prod g with hb
    change ‖(1 - S.EB k (C j)ᶜ) a - Df S k M (M \ C j) b‖ ≤ _
    have hloc := prod_loc (U := fun _ : J => M) (L := fun j => M \ C j) h hκ (fun _ => Set.sdiff_subset) (fun _ => le_refl M) hB hg hg0 l
    have hbn : ‖b‖ ≤ ‖g‖ := prod_norm_le (U := fun _ : J => M) (L := fun j => M \ C j) (fun _ => Set.sdiff_subset) l g
    rw [← hb] at hloc
    set z := S.EB k (B l.length) b with hz
    have hz1 : S.EB k (B l.length) z = z := EB_idem S k _ b
    have hz2 : ‖z‖ ≤ ‖g‖ := (EB_apply_norm_le S k _ b).trans hbn
    have hzM : S.EB k M z = z := by rw [hz, EB_mono S k (hB _)]
    have k1 : ‖(1 - S.EB k (C j)ᶜ) z - Df S k M (M \ C j) z‖ ≤ κ * ‖g‖ := by
      rw [one_sub_ap, Df_ap, hzM, show z - S.EB k (C j)ᶜ z - (z - S.EB k (M \ C j) z) = -(S.EB k (C j)ᶜ z - S.EB k (M \ C j) z) by abel, norm_neg]
      refine (h _ (hB _) (C j)ᶜ (M \ C j) (fun x hx => hx.2) (fun x hx hx' y hy => ?_) z hz1).trans (mul_le_mul_of_nonneg_left hz2 hκ)
      by_contra hc
      exact hx' ⟨hin _ hl' x y hy (not_le.1 hc), hx⟩
    have e : (1 - S.EB k (C j)ᶜ) a - Df S k M (M \ C j) b = (1 - S.EB k (C j)ᶜ) (a - b) + (1 - S.EB k (C j)ᶜ) (b - z) +
        ((1 - S.EB k (C j)ᶜ) z - Df S k M (M \ C j) z) - Df S k M (M \ C j) (b - z) := by
      simp only [map_sub]; abel
    have n1 : ∀ v : S.L2 ι k, ‖(1 - S.EB k (C j)ᶜ) v‖ ≤ ‖v‖ := fun v => by rw [one_sub_ap]; exact EB_sub_norm_le S k _ v
    have n2' := n1 (a - b)
    have n3 := (n1 (b - z)).trans hloc
    have n4 := (Df_norm_le (Set.sdiff_subset : M \ C j ⊆ M) (b - z)).trans hloc
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add₃_le) le_rfl).trans ?_)
    have hx : 0 ≤ κ * ‖g‖ := by positivity
    have e2 : 2 * (((l.length + 1 : ℕ) : ℝ)) ^ 2 * (κ * ‖g‖) =
        2 * (l.length : ℝ) ^ 2 * (κ * ‖g‖) + 2 * (l.length * (2 * κ * ‖g‖)) + 2 * (κ * ‖g‖) := by push_cast; ring
    rw [e2]
    linarith

/-- A product of sums is bounded by the number of terms times the largest term. -/
theorem prod_sum_le [DecidableEq J] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (D : J → ℕ → X →L[ℂ] X) (p : ℕ) (f : X) {ε : ℝ} (l : List J) (hl : l.Nodup)
    (G : X →L[ℂ] X) (h : ∀ m : J → ℕ, (∀ j ∈ l, m j < p) → ‖G ((l.map fun j => D j (m j)).prod f)‖ ≤ ε) :
    ‖G ((l.map fun j => ∑ n ∈ Finset.range p, D j n).prod f)‖ ≤ (p : ℝ) ^ l.length * ε := by
  induction l generalizing G with
  | nil => simpa using h (fun _ => 0) (by simp)
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.length_cons]
    change ‖G ((∑ n ∈ Finset.range p, D j n) ((l.map fun j => ∑ n ∈ Finset.range p, D j n).prod f))‖ ≤ _
    rw [sum_apply, map_sum]
    refine (norm_sum_le_of_le (Finset.range p) (n := fun _ =>(p : ℝ) ^ l.length * ε) fun n hn => ?_).trans_eq ?_
    · refine ih hl.2 (G.comp (D j n)) fun m hm => ?_
      have := h (Function.update m j n) (fun i hi => ?_)
      · rw [List.map_cons, List.prod_cons, Function.update_self] at this
        have e : (l.map fun i => D i (Function.update m j n i)) = l.map fun i => D i (m i) :=
          List.map_congr_left fun i hi => by
            have hij : i ≠ j := by rintro rfl; exact hl.1 hi
            rw [Function.update_of_ne hij]
        rw [e] at this
        exact this
      · by_cases hij : i = j
        · rw [hij, Function.update_self]; exact Finset.mem_range.1 hn
        · rw [Function.update_of_ne hij]; exact hm i ((List.mem_cons.1 hi).resolve_left hij)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end lists

/-! ### Vectors of bounded energy -/

section energy
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- A vector with energies at most `y` is `e^{-nH}` of a vector that is not much longer. -/
theorem energy_inv {A : X →L[ℂ] X} (hA : A.IsPositive) {y : ℝ} {f : X} (hf : EnergiesIn A (Set.Iic y) f) (n : ℕ) :
    ∃ f' : X, (A ^ n) f' = f ∧ ‖f'‖ ≤ Real.exp (y * n) * ‖f‖ := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  set g : ℝ → ℝ := fun x => ((max x (Real.exp (-y)))⁻¹) ^ n with hg
  have hpos : ∀ x : ℝ, 0 < max x (Real.exp (-y)) := fun x => lt_max_of_lt_right (Real.exp_pos _)
  have hgc : Continuous g := ((continuous_id.max continuous_const).inv₀ fun x => (hpos x).ne').pow n
  have hG : cfc (fun x : ℝ => x ^ n * g x - 1) A f = 0 := by
    refine hf _ (((continuous_id.pow n).mul hgc).sub continuous_const) fun E hE => ?_
    have h1 : max (Real.exp (-E)) (Real.exp (-y)) = Real.exp (-E) := max_eq_left (Real.exp_le_exp.2 (neg_le_neg hE))
    simp only [hg, h1]
    rw [← mul_pow, mul_inv_cancel₀ (Real.exp_pos _).ne', one_pow, sub_self]
  have e : cfc (fun x : ℝ => x ^ n * g x - 1) A = A ^ n * cfc g A - 1 := by
    rw [cfc_sub (fun x : ℝ => x ^ n * g x) (fun _ => 1) A ((continuous_id.pow n).mul hgc).continuousOn continuous_const.continuousOn,
      cfc_mul (fun x : ℝ => x ^ n) g A (continuous_id.pow n).continuousOn hgc.continuousOn, cfc_pow_id A n hsa, cfc_const_one ℝ A hsa]
  rw [e] at hG
  refine ⟨cfc g A f, ?_, ?_⟩
  · have : (A ^ n) (cfc g A f) - f = 0 := hG
    exact sub_eq_zero.1 this
  · refine ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le (Real.exp_pos _).le fun x _ => ?_) f
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.2 (hpos x).le) n), mul_comm y, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (inv_nonneg.2 (hpos x).le) ?_ n
    rw [inv_le_comm₀ (hpos x) (Real.exp_pos y), ← Real.exp_neg]
    exact le_max_right _ _

end energy

/-! ### Separated indices -/

/-- If every index has at most two near ones, among `q > 2 n₀` indices there are `n₀ + 1` that are not near each other. -/
theorem exists_separated {J : Type} [Fintype J] [DecidableEq J] (near : J → J → Prop) (hr : ∀ i, near i i) (hs : ∀ i j, near i j → near j i) {n₀ : ℕ}
    (hc : ∀ i, {j | near i j}.ncard ≤ 2) (hq : 2 * n₀ < Fintype.card J) :
    ∃ K : Finset J, K.card = n₀ + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ¬ near i j := by
  classical
  have key : ∀ m ≤ n₀ + 1, ∃ K : Finset J, K.card = m ∧ ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ¬ near i j := by
    intro m
    induction m with
    | zero => intro _; exact ⟨∅, rfl, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨K, hK, hsep⟩ := ih (by omega)
      by_cases hex : ∃ j, j ∉ K ∧ ∀ i ∈ K, ¬ near i j
      · obtain ⟨j, hj, hjn⟩ := hex
        refine ⟨insert j K, by rw [Finset.card_insert_of_notMem hj, hK], ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
        · exact absurd (ha'.trans hb'.symm) hab
        · rw [ha']; exact fun h => hjn b hb' (hs _ _ h)
        · rw [hb']; exact hjn a ha'
        · exact hsep a ha' b hb' hab
      · exfalso
        push Not at hex
        have hcov : (Finset.univ : Finset J) ⊆ K.biUnion fun i => Finset.univ.filter fun j => near i j := by
          intro j _
          rw [Finset.mem_biUnion]
          by_cases hj : j ∈ K
          · exact ⟨j, hj, Finset.mem_filter.2 ⟨Finset.mem_univ j, hr j⟩⟩
          · obtain ⟨i, hi, hn⟩ := hex j hj
            exact ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ j, hn⟩⟩
        have hle : ∀ i ∈ K, (Finset.univ.filter fun j => near i j).card ≤ 2 := by
          intro i _
          have e : ({j | near i j} : Set J) = ↑(Finset.univ.filter fun j => near i j) := by ext j; simp
          have := hc i
          rwa [e, Set.ncard_coe_finset] at this
        have h1 := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul K _ 2 hle))
        rw [Finset.card_univ, smul_eq_mul, hK] at h1
        omega
  exact key (n₀ + 1) le_rfl

end Clus

end IsingCompleteness
