-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersOps

/-!
# Clusters: an empty collar (Proposition 3.3), at a fixed scale
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

section collar
variable {S : ScalingSequence} {k : ℕ} {ι : Type} [Fintype ι]

theorem prod_one_sub_norm_le {J : Type} (Cs : J → Set (ι × Plane)) (l : List J) (u : S.L2 ι k) :
    ‖(l.map fun j => 1 - S.EB k (Cs j)ᶜ).prod u‖ ≤ ‖u‖ := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons]
    change ‖(1 - S.EB k (Cs j)ᶜ) ((l.map fun j => 1 - S.EB k (Cs j)ᶜ).prod u)‖ ≤ _
    rw [one_sub_ap]
    exact (EB_sub_norm_le S k _ _).trans ih

/-- One excited piece: a product of differences is small on the functions of the spins that are far from the piece of one factor. -/
theorem prod_far {q : ℕ} {M : Set (ι × Plane)} {s κ R₀ : ℝ} (hs : 0 ≤ s) (hQ : QlOn S k M s κ) (hκ : 0 ≤ κ) (hsR : (q + 1) * s + 2 ≤ R₀)
    {U L : Fin q → Set (ι × Plane)} (hL : ∀ j, L j ⊆ U j) (hU : ∀ j, U j ⊆ M) (i : Fin q) (x : ι × Plane)
    (hx : ∀ x' ∈ U i, x' ∉ L i → x'.1 = x.1 ∧ dist x'.2 x.2 ≤ 2) {u : S.L2 ι k}
    (hu : S.EB k (M \ {x' | x'.1 = x.1 ∧ dist x'.2 x.2 < R₀}) u = u) :
    ‖((List.finRange q).map fun j => Df S k (U j) (L j)).prod u‖ ≤ (2 * q + 1) * κ * ‖u‖ := by
  let Y : ℕ → Set (ι × Plane) := fun m => {x' | x' ∈ M ∧ (x'.1 = x.1 → R₀ - m * s ≤ dist x'.2 x.2)}
  have hY : ∀ m, Y m ⊆ M := fun m x' h => h.1
  have hY0 : Y 0 = M \ {x' | x'.1 = x.1 ∧ dist x'.2 x.2 < R₀} := by
    ext x'
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h3 => ?_⟩
      have := h2 h3.1
      simp only [Nat.cast_zero, zero_mul, sub_zero] at this
      exact absurd h3.2 (not_lt.2 this)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h3 => ?_⟩
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      by_contra h4
      exact h2 ⟨h3, not_le.1 h4⟩
  have hg : ∀ m, Grow M s (Y m) (Y (m + 1)) := by
    intro m x' hx' y hy hd
    refine ⟨hx', fun h3 => ?_⟩
    have h4 := hy.2 h3
    have h5 : dist y x.2 ≤ dist x'.2 y + dist x'.2 x.2 := by rw [dist_comm x'.2 y]; exact dist_triangle _ _ _
    simp only at h4
    push_cast
    linarith
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange i)
  have hlen : l₂.length ≤ q := by
    have := congrArg List.length hl
    rw [List.length_finRange, List.length_append, List.length_cons] at this
    omega
  rw [hl, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  set y := (l₂.map fun j => Df S k (U j) (L j)).prod u with hy
  change ‖(l₁.map fun j => Df S k (U j) (L j)).prod (Df S k (U i) (L i) y)‖ ≤ _
  refine (prod_norm_le hL l₁ _).trans ?_
  have hloc := prod_loc hQ hκ hL hU hY hg (by rw [hY0]; exact hu) l₂
  rw [← hy] at hloc
  have hyn : ‖y‖ ≤ ‖u‖ := prod_norm_le hL l₂ u
  set z := S.EB k (Y l₂.length) y with hz
  have hz1 : S.EB k (Y l₂.length) z = z := EB_idem S k _ y
  have hz2 : ‖z‖ ≤ ‖u‖ := (EB_apply_norm_le S k _ y).trans hyn
  have hlen' : (l₂.length : ℝ) ≤ q := by exact_mod_cast hlen
  have h1 : ‖Df S k (U i) (L i) z‖ ≤ κ * ‖u‖ := by
    refine (hQ _ (hY _) (U i) (L i) (hL i) (fun x' hx1 hx2 y' hy' => ?_) z hz1).trans (mul_le_mul_of_nonneg_left hz2 hκ)
    obtain ⟨e1, e2⟩ := hx x' hx1 hx2
    have h3 := hy'.2 e1
    simp only at h3
    have h4 : dist y' x.2 ≤ dist x'.2 y' + dist x'.2 x.2 := by rw [dist_comm x'.2 y']; exact dist_triangle _ _ _
    have h5 : (l₂.length : ℝ) * s ≤ q * s := mul_le_mul_of_nonneg_right hlen' hs
    linarith
  have h2 : ‖Df S k (U i) (L i) (y - z)‖ ≤ q * (2 * κ * ‖u‖) :=
    (Df_norm_le (hL i) _).trans (hloc.trans (mul_le_mul_of_nonneg_right hlen' (by positivity)))
  have e : Df S k (U i) (L i) y = Df S k (U i) (L i) z + Df S k (U i) (L i) (y - z) := by rw [← map_add]; congr 1; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

theorem onRow_sdiff (R : ℕ) (A B : Set (ι × Plane)) : onRow R A \ onRow R B = onRow R (A \ B) := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h1.2, fun h => h2 ⟨h1.1, h⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.1⟩, fun h => h2.2 h.2⟩

/-- **One term of the expansion.** -/
theorem one_term {C d₀ ν : ℝ} (hM : MixAt S k C d₀ ν) (hC : 0 ≤ C) (hf : RowFacts S ι k) {q n₀ p : ℕ} (hq0 : 0 < q) (hq : 2 * n₀ < q)
    {M : Set (ι × Plane)} (hMp : Covered p M) {s κ R₀ : ℝ} (hs : 0 ≤ s) (hQ : QlOn S k M s κ) (hκ : 0 ≤ κ) (hsR : (q + 1) * s + 2 ≤ R₀)
    {Cs : Fin q → Set (ι × Plane)} (hthin : ∀ z : ι × Plane, {j : Fin q | ∃ x ∈ Cs j, x.1 = z.1 ∧ dist x.2 z.2 ≤ 4 * R₀}.ncard ≤ 2)
    {U L : Fin q → Set (ι × Plane)} (hL : ∀ j, L j ⊆ U j) (hU : ∀ j, U j ⊆ M) (hUC : ∀ j, ∀ x ∈ U j, x ∉ L j → x ∈ Cs j)
    (hUL : ∀ j, ∀ x ∈ U j, x ∉ L j → ∀ x' ∈ U j, x' ∉ L j → x'.1 = x.1 ∧ dist x'.2 x.2 ≤ 2)
    (hd : d₀ ≤ 2 * R₀) {n : ℕ} (hn : 0 < n) (hdn : d₀ ≤ (2 * n : ℕ)) {δT δd : ℝ} (hδT : C * p * Real.exp (-(ν * (2 * n : ℕ))) ≤ δT)
    (hδd : C * (p + p : ℕ) * Real.exp (-(ν * (2 * R₀))) ≤ δd) (h1 : 4 * δT ≤ 1) (h2 : 3 * (n₀ + 1 : ℕ) * δd ≤ 1) {y : ℝ} {f : S.L2 ι k}
    (hE : EnergiesIn (S.step1 ι k) (Set.Iic y) f) :
    ‖((List.finRange q).map fun j => Df S k (U j) (L j)).prod f‖ ≤
      Real.sqrt ((2 * (4 * δT) ^ (n₀ + 1) + 2 * 2 ^ (n₀ + 1) * (6 * (n₀ + 1 : ℕ) * δd)) + 2 ^ (n₀ + 1) * (2 * ((2 * q + 1) * κ))) *
        (Real.exp (y * n) * ‖f‖) := by
  classical
  have hR := hf.R_pos
  have hR₀ : 0 < R₀ := by have : 0 ≤ ((q : ℝ) + 1) * s := by positivity
                          linarith
  have hδT0 : 0 ≤ δT := le_trans (by positivity) hδT
  have hδd0 : 0 ≤ δd := le_trans (by positivity) hδd
  by_cases hemp : ∃ j, ∀ x ∈ U j, x ∈ L j
  · obtain ⟨j, hj⟩ := hemp
    have e : Df S k (U j) (L j) = 0 := by
      have : U j = L j := Set.Subset.antisymm hj (hL j)
      unfold Df; rw [this, sub_self]
    have h0 : ((List.finRange q).map fun j => Df S k (U j) (L j)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨j, List.mem_finRange j, e⟩)
    rw [h0, zero_apply, norm_zero]; positivity
  push Not at hemp
  choose x hx1 hx2 using hemp
  -- the separated pieces
  have hnear : ∀ i : Fin q, {j | (x i).1 = (x j).1 ∧ dist (x i).2 (x j).2 ≤ 4 * R₀}.ncard ≤ 2 := by
    intro i
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (hthin (x i))
    rintro j ⟨h3, h4⟩
    exact ⟨x j, hUC j _ (hx1 j) (hx2 j), h3.symm, by rw [dist_comm]; exact h4⟩
  obtain ⟨K, hK, hsep⟩ := exists_separated (fun i j : Fin q => (x i).1 = (x j).1 ∧ dist (x i).2 (x j).2 ≤ 4 * R₀) (n₀ := n₀)
    (fun i => ⟨rfl, by rw [dist_self]; positivity⟩) (fun i j h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩)
    hnear (by rw [Fintype.card_fin]; exact hq)
  set G := ((List.finRange q).map fun j => Df S k (U j) (L j)).prod with hG
  set h := G f with hh
  set v := (((List.finRange q).reverse).map fun j => Df S k (U j) (L j)).prod h with hv
  have hne : (List.finRange q).reverse ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [List.length_reverse, List.length_finRange, List.length_nil] at this; omega
  have hvM : S.EB k M v = v := prod_range hL hU hne h
  have hvn : ‖v‖ ≤ ‖h‖ := prod_norm_le hL _ h
  let a : Fin q → Set (ι × Plane) := fun i => {x' | x' ∈ M ∧ x'.1 = (x i).1 ∧ dist x'.2 (x i).2 < R₀}
  have hMa : ∀ i, M \ a i = M \ {x' | x'.1 = (x i).1 ∧ dist x'.2 (x i).2 < R₀} := by
    intro i; ext x'
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  -- every piece is excited
  have hexc : ∀ i, ‖S.EB k (M \ a i) v‖ ≤ (2 * q + 1) * κ * ‖h‖ := by
    intro i
    set u := S.EB k (M \ a i) v with hu
    have hu1 : S.EB k (M \ a i) u = u := EB_idem S k _ v
    have h3 := prod_far hs hQ hκ hsR hL hU i (x i) (fun x' h4 h5 => hUL i _ (hx1 i) (hx2 i) x' h4 h5) (u := u) (by rw [← hMa]; exact hu1)
    have h4 : ⟪u, u⟫_ℂ = ⟪G u, h⟫_ℂ := by
      rw [hG, prod_inner, ← hv]
      conv_lhs => rw [hu, EB_inner, ← hu, hu1]
      rw [hu, EB_inner]
    have h5 : ‖u‖ ^ 2 ≤ (2 * q + 1) * κ * ‖u‖ * ‖h‖ := by
      have h6 : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
      rw [← h6, h4]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right (a := ‖u‖) ?_ h0
      calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := by ring
        _ ≤ _ := h5
        _ = _ := by ring
  -- the matrix element
  have key := nex (J := Fin q) (K := K) (a := fun i => onRow (S.R k) (a i)) (W := onRow (S.R k) M) (n := 2 * n) (p := p) (v := v) (d := 2 * R₀)
    (δT := δT) (δd := δd) (τ := (2 * q + 1) * κ * ‖h‖) hM hC hR (by omega) hdn (hf.shift _) (fun z hz => hz.1)
    (by have := Covered.patched hR hMp (fun _ => 0); rwa [shiftSites_zero] at this) (fun i _ => onRow_mono fun x' h => h.1) hd (by positivity)
    (by
      intro i hi j hj hij z hz w hw hzw
      obtain ⟨-, -, z1, z2⟩ := hz
      obtain ⟨-, -, w1, w2⟩ := hw
      have z2' : dist (pos (S.R k) z.2) (x i).2 < R₀ := z2
      have w2' : dist (pos (S.R k) w.2) (x j).2 < R₀ := w2
      simp only at z1 w1
      have hnn := hsep i hi j hj hij
      have hsame : (x i).1 = (x j).1 := by rw [← z1, ← w1, hzw]
      have hfar : 4 * R₀ < dist (x i).2 (x j).2 := by
        by_contra hc; exact hnn ⟨hsame, not_lt.1 hc⟩
      have t1 : dist (x i).2 (x j).2 ≤ dist (pos (S.R k) z.2) (x i).2 + (dist (pos (S.R k) z.2) (pos (S.R k) w.2) + dist (pos (S.R k) w.2) (x j).2) := by
        rw [dist_comm (pos (S.R k) z.2) (x i).2]
        exact (dist_triangle _ (pos (S.R k) z.2) _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      linarith)
    hδT hδd h1 (by rw [hK]; exact h2) hvM (fun i _ => by rw [onRow_sdiff]; exact hexc i) (by positivity)
  rw [hK] at key
  set Q := (2 * (4 * δT) ^ (n₀ + 1) + 2 * 2 ^ (n₀ + 1) * (6 * (n₀ + 1 : ℕ) * δd)) + 2 ^ (n₀ + 1) * (2 * ((2 * q + 1) * κ)) with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  have key2 : ‖⟪v, S.compL2 k (shiftTime fun _ => 2 * n * S.R k) v⟫_ℂ‖ ≤ Q * ‖h‖ ^ 2 := by
    refine key.trans ?_
    have a1 : ‖v‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hvn 2
    have a2 : (2 * q + 1) * κ * ‖h‖ * ‖v‖ ≤ (2 * q + 1) * κ * ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_left hvn (by positivity)
    calc _ ≤ (2 * (4 * δT) ^ (n₀ + 1) + 2 * 2 ^ (n₀ + 1) * (6 * (n₀ + 1 : ℕ) * δd)) * ‖h‖ ^ 2 +
          2 ^ (n₀ + 1) * (2 * ((2 * q + 1) * κ * ‖h‖ * ‖h‖)) := by gcongr
      _ = _ := by rw [hQdef]; ring
  -- the energy
  obtain ⟨f', hf1, hf2⟩ := energy_inv (hf.heat_pos fun _ => S.R k) hE n
  change (S.step1 ι k ^ n) f' = f at hf1
  have hvr : S.EB k Set.univ v = v := by rw [← hvM, EB_mono S k (Set.subset_univ M)]
  set A := S.step1 ι k with hA
  have sa : ∀ g g' : S.L2 ι k, ⟪(A ^ n) g, g'⟫_ℂ = ⟪g, (A ^ n) g'⟫_ℂ := by
    have hsa : IsSelfAdjoint (A ^ n) := (hf.heat_pos fun _ => S.R k).isSelfAdjoint.pow n
    intro g g'
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.isSelfAdjoint_iff'.1 hsa]
  have b1 : ‖(A ^ n) v‖ ≤ Real.sqrt Q * ‖h‖ := by
    have e1 : ⟪(A ^ n) v, (A ^ n) v⟫_ℂ = ⟪v, S.compL2 k (shiftTime fun _ => 2 * n * S.R k) v⟫_ℂ := by
      rw [sa]
      have e2 : (A ^ n) ((A ^ n) v) = (A ^ (2 * n)) v := by rw [two_mul, pow_add]; rfl
      rw [e2, hA, step1_pow hf (by omega)]
      simp only [ScalingSequence.heatN, ContinuousLinearMap.comp_apply]
      rw [hvr, ← EB_inner, hvr]
    have e3 : ‖(A ^ n) v‖ ^ 2 ≤ Q * ‖h‖ ^ 2 := by
      have h6 : ‖⟪(A ^ n) v, (A ^ n) v⟫_ℂ‖ = ‖(A ^ n) v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
      rw [← h6, e1]; exact key2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hQ0]; exact e3
  have b2 : ‖h‖ ^ 2 ≤ Real.exp (y * n) * ‖f‖ * (Real.sqrt Q * ‖h‖) := by
    have h6 : ‖⟪h, h⟫_ℂ‖ = ‖h‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    have e4 : ⟪h, h⟫_ℂ = ⟪f', (A ^ n) v⟫_ℂ := by
      conv_lhs => rw [hh, hG, prod_inner, ← hG, ← hh, ← hv, ← hf1]
      exact sa f' v
    rw [← h6, e4]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hf2 b1 (norm_nonneg _) (by positivity))
  rcases (norm_nonneg h).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right (a := ‖h‖) ?_ h0
    calc ‖h‖ * ‖h‖ = ‖h‖ ^ 2 := by ring
      _ ≤ _ := b2
      _ = _ := by ring

/-- **Proposition 3.3 at a fixed scale.** -/
theorem collar_fixed {C d₀ ν : ℝ} (hM : MixAt S k C d₀ ν) (hC : 0 ≤ C) (hf : RowFacts S ι k) {q n₀ p : ℕ} (hq0 : 0 < q) (hq : 2 * n₀ < q)
    {M : Set (ι × Plane)} (hMp : Covered p M) {s κ R₀ : ℝ} (hs : 0 ≤ s) (hQ : QlOn S k M s κ) (hκ : 0 ≤ κ) (hsR : (q + 1) * s + 2 ≤ R₀)
    {Cs : Fin q → Set (ι × Plane)} (hthin : ∀ z : ι × Plane, {j : Fin q | ∃ x ∈ Cs j, x.1 = z.1 ∧ dist x.2 z.2 ≤ 4 * R₀}.ncard ≤ 2)
    {B : ℕ → Set (ι × Plane)} (hB : ∀ n, B n ⊆ M) (hg : ∀ n, Grow M s (B n) (B (n + 1)))
    (hin : ∀ n < q, ∀ x : ι × Plane, ∀ y, (x.1, y) ∈ B n → dist x.2 y < s → x ∈ M)
    (hd : d₀ ≤ 2 * R₀) {n : ℕ} (hn : 0 < n) (hdn : d₀ ≤ (2 * n : ℕ)) {δT δd : ℝ} (hδT : C * p * Real.exp (-(ν * (2 * n : ℕ))) ≤ δT)
    (hδd : C * (p + p : ℕ) * Real.exp (-(ν * (2 * R₀))) ≤ δd) (h1 : 4 * δT ≤ 1) (h2 : 3 * (n₀ + 1 : ℕ) * δd ≤ 1) {y : ℝ} {f : S.L2 ι k}
    (hE : EnergiesIn (S.step1 ι k) (Set.Iic y) f) :
    ‖(List.ofFn fun j => 1 - S.EB k (Cs j)ᶜ).prod f‖ ≤ 2 * ‖f - S.EB k (B 0) f‖ + (2 * (q : ℝ) ^ 2 * κ + (p : ℝ) ^ q *
      (Real.sqrt ((2 * (4 * δT) ^ (n₀ + 1) + 2 * 2 ^ (n₀ + 1) * (6 * (n₀ + 1 : ℕ) * δd)) + 2 ^ (n₀ + 1) * (2 * ((2 * q + 1) * κ))) *
        Real.exp (y * n))) * ‖f‖ := by
  classical
  obtain ⟨z, hz⟩ := hMp
  set l := List.finRange q with hl
  have hlen : l.length = q := List.length_finRange
  rw [List.ofFn_eq_map, ← hl]
  set g := S.EB k (B 0) f with hgdef
  have hg0 : S.EB k (B 0) g = g := EB_idem S k _ f
  have hgn : ‖g‖ ≤ ‖f‖ := EB_apply_norm_le S k _ f
  -- the tiles
  let Sg : Fin q → ℕ → Set (ι × Plane) := fun j m => {x | x ∈ M ∧ (x ∈ Cs j → ∃ i : Fin p, i.1 < m ∧ (z i).1 = x.1 ∧ dist x.2 (z i).2 ≤ 1)}
  have Sg0 : ∀ j, Sg j 0 = M \ Cs j := by
    intro j; ext x
    exact ⟨fun h => ⟨h.1, fun hc => by obtain ⟨i, hi, -⟩ := h.2 hc; omega⟩, fun h => ⟨h.1, fun hc => absurd hc h.2⟩⟩
  have Sgp : ∀ j, Sg j p = M := by
    intro j; ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ => by obtain ⟨i, hi⟩ := hz x h; exact ⟨i, i.2, hi⟩⟩⟩
  have Sgm : ∀ j m, Sg j m ⊆ Sg j (m + 1) := fun j m x h => ⟨h.1, fun hc => by obtain ⟨i, hi, h'⟩ := h.2 hc; exact ⟨i, by omega, h'⟩⟩
  have Sgd : ∀ j m x, x ∈ Sg j (m + 1) → x ∉ Sg j m → x ∈ Cs j ∧ ∃ i : Fin p, i.1 = m ∧ (z i).1 = x.1 ∧ dist x.2 (z i).2 ≤ 1 := by
    intro j m x h h'
    have hc : x ∈ Cs j := by by_contra hc; exact h' ⟨h.1, fun h'' => absurd h'' hc⟩
    obtain ⟨i, hi, hi'⟩ := h.2 hc
    refine ⟨hc, i, ?_, hi'⟩
    by_contra hne
    exact h' ⟨h.1, fun _ => ⟨i, by omega, hi'⟩⟩
  have hsum : ∀ j, Df S k M (M \ Cs j) = ∑ m ∈ Finset.range p, Df S k (Sg j (m + 1)) (Sg j m) := by
    intro j
    have := Finset.sum_range_sub (fun m => S.EB k (Sg j m)) p
    unfold Df
    rw [this, Sgp, Sg0]
  have t3 : ‖(l.map fun j => Df S k M (M \ Cs j)).prod f‖ ≤ (p : ℝ) ^ q *
      (Real.sqrt ((2 * (4 * δT) ^ (n₀ + 1) + 2 * 2 ^ (n₀ + 1) * (6 * (n₀ + 1 : ℕ) * δd)) + 2 ^ (n₀ + 1) * (2 * ((2 * q + 1) * κ))) *
        (Real.exp (y * n) * ‖f‖)) := by
    have := prod_sum_le (fun (j : Fin q) m => Df S k (Sg j (m + 1)) (Sg j m)) p f l (List.nodup_finRange q) (1 : S.L2 ι k →L[ℂ] S.L2 ι k)
      (fun m _ => one_term hM hC hf hq0 hq ⟨z, hz⟩ hs hQ hκ hsR hthin (U := fun j => Sg j (m j + 1)) (L := fun j => Sg j (m j)) (fun j => Sgm j _)
        (fun j x h => h.1) (fun j x h h' => (Sgd j _ x h h').1)
        (fun j x h h' x' g' g'' => by
          obtain ⟨-, i, hi, i1, i2⟩ := Sgd j _ x h h'
          obtain ⟨-, i', hi', i1', i2'⟩ := Sgd j _ x' g' g''
          have : i = i' := Fin.ext (hi.trans hi'.symm)
          subst this
          refine ⟨i1'.symm.trans i1, ?_⟩
          calc dist x'.2 x.2 ≤ dist x'.2 (z i).2 + dist (z i).2 x.2 := dist_triangle _ _ _
            _ ≤ 1 + 1 := add_le_add i2' (by rw [dist_comm]; exact i2)
            _ = 2 := by norm_num) hd hn hdn hδT hδd h1 h2 hE)
    rw [hlen] at this
    simp only [hsum]
    exact this
  have t1 := prod_replace hQ hκ Cs hB hg hin hg0 l hlen.le
  rw [hlen] at t1
  have t2 : ‖(l.map fun j => Df S k M (M \ Cs j)).prod (g - f)‖ ≤ ‖f - g‖ := by
    rw [norm_sub_rev f g]
    exact prod_norm_le (U := fun _ : Fin q => M) (L := fun j => M \ Cs j) (fun _ => Set.sdiff_subset) l (g - f)
  have t4 : ‖(l.map fun j => 1 - S.EB k (Cs j)ᶜ).prod (f - g)‖ ≤ ‖f - g‖ := prod_one_sub_norm_le Cs l (f - g)
  have e : (l.map fun j => 1 - S.EB k (Cs j)ᶜ).prod f = (l.map fun j => 1 - S.EB k (Cs j)ᶜ).prod (f - g) +
      ((l.map fun j => 1 - S.EB k (Cs j)ᶜ).prod g - (l.map fun j => Df S k M (M \ Cs j)).prod g) +
      ((l.map fun j => Df S k M (M \ Cs j)).prod (g - f) + (l.map fun j => Df S k M (M \ Cs j)).prod f) := by
    rw [map_sub, map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ((add_le_add (add_le_add t4 t1) (add_le_add t2 t3)).trans ?_))
  have t5 : 2 * (q : ℝ) ^ 2 * (κ * ‖g‖) ≤ 2 * (q : ℝ) ^ 2 * (κ * ‖f‖) := by gcongr
  linarith

end collar

end Clus

end IsingCompleteness
