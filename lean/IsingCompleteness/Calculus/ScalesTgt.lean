-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Grids

/-!
# Short lists of new cells for tame symbols

The cells of the grids of the scale `M`, used for operators of a scale `R` between `M` and `2 M`: a tame symbol reaches only cells whose base points lie in balls of radius `e^{4 M^{1/100}}`, so there are short lists of new cells.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Scales

/-! ### Counting -/

theorem icc_card_le (u v : ℝ) (h : 0 ≤ v - u + 1) : ((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) ≤ v - u + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.le_ceil u
  have h2 := Int.floor_le v
  rcases le_total 0 (⌊v⌋ + 1 - ⌈u⌉) with h3 | h3
  · have : (((⌊v⌋ + 1 - ⌈u⌉).toNat : ℤ) : ℝ) = ((⌊v⌋ + 1 - ⌈u⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h3]
    have h4 : ((⌊v⌋ + 1 - ⌈u⌉).toNat : ℝ) = ⌊v⌋ + 1 - ⌈u⌉ := by exact_mod_cast this
    rw [h4]; linarith
  · rw [Int.toNat_of_nonpos h3]; simpa using h

/-- The tiles of a grid whose centres lie in given balls. -/
theorem centres_fin {ι : Type} [Fintype ι] {ℓ R : ℝ} (ϱ : ℝ) (a : Plane) (hℓ : 0 < ℓ) (hR : 0 ≤ R) (z : ι → Plane) :
    ∃ F : Finset (ι × (gridCut ℓ ϱ a).Z), (∀ i c, dist ((gridCut ℓ ϱ a).z c) (z i) ≤ R → (i, c) ∈ F) ∧ (F.card : ℝ) ≤ Fintype.card ι * (2 * R / ℓ + 3) ^ 2 := by
  classical
  let I₁ : ι → Finset ℤ := fun i => Finset.Icc ⌈((z i).1 - a.1 - R) / ℓ - 1⌉ ⌊((z i).1 - a.1 + R) / ℓ⌋
  let I₂ : ι → Finset ℤ := fun i => Finset.Icc ⌈((z i).2 - a.2 - R) / ℓ - 1⌉ ⌊((z i).2 - a.2 + R) / ℓ⌋
  let F : Finset (ι × (ℤ × ℤ)) := Finset.univ.biUnion fun i => ({i} : Finset ι) ×ˢ (I₁ i ×ˢ I₂ i)
  refine ⟨F, ?_, ?_⟩
  · intro i c h1
    change dist ((a.1 + ℓ * ((c.1 : ℝ) + 1 / 2), a.2 + ℓ * ((c.2 : ℝ) + 1 / 2)) : Plane) (z i) ≤ R at h1
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at h1
    have key : ∀ (b w : ℝ) (k : ℤ), -R ≤ b + ℓ * ((k : ℝ) + 1 / 2) - w ∧ b + ℓ * ((k : ℝ) + 1 / 2) - w ≤ R → k ∈ Finset.Icc ⌈(w - b - R) / ℓ - 1⌉ ⌊(w - b + R) / ℓ⌋ := fun b w k h3 => by
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, sub_le_iff_le_add, div_le_iff₀ hℓ, le_div_iff₀ hℓ]
      constructor <;> nlinarith [h3.1, h3.2]
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩
    exact Finset.mem_product.2 ⟨Finset.mem_singleton_self i, Finset.mem_product.2 ⟨key _ _ _ h1.1, key _ _ _ h1.2⟩⟩
  · have hb : 0 ≤ 2 * R / ℓ + 3 := by positivity
    have h1 : ∀ i, ((({i} : Finset ι) ×ˢ (I₁ i ×ˢ I₂ i)).card : ℝ) ≤ (2 * R / ℓ + 3) ^ 2 := fun i => by
      have k : ∀ w b : ℝ, ((Finset.Icc ⌈(w - b - R) / ℓ - 1⌉ ⌊(w - b + R) / ℓ⌋).card : ℝ) ≤ 2 * R / ℓ + 3 := fun w b => by
        have e : (w - b + R) / ℓ - ((w - b - R) / ℓ - 1) + 1 = 2 * R / ℓ + 2 := by field_simp; ring
        have h2 := icc_card_le ((w - b - R) / ℓ - 1) ((w - b + R) / ℓ) (by rw [e]; positivity)
        rw [e] at h2; linarith
      rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product, sq]
      push_cast
      exact mul_le_mul (k _ _) (k _ _) (Nat.cast_nonneg _) hb
    calc (F.card : ℝ) ≤ ∑ i : ι, ((({i} : Finset ι) ×ˢ (I₁ i ×ˢ I₂ i)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, (2 * R / ℓ + 3) ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Numbers -/

theorem two_rpow_hundredth : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 4 / 3 := by
  have h1 : (2 : ℝ) ≤ (4 / 3) ^ (100 : ℕ) := by norm_num
  calc (2 : ℝ) ^ (1 / 100 : ℝ) ≤ ((4 / 3 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    _ = 4 / 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- The lists are short: a fixed number times `e^{8 M^{1/100}}` is at most `e^{M^{1/40}}`. -/
theorem short_num (K : ℝ) : ∀ᶠ M : ℝ in atTop, K * Real.exp (4 * M ^ (1 / 100 : ℝ)) ^ 2 ≤ Real.exp (M ^ (1 / 40 : ℝ)) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (max 9 K), eventually_ge_atTop (1 : ℝ)] with M h1 h2
  set x := M ^ (1 / 100 : ℝ) with hx
  have h3 : 9 ≤ x := (le_max_left _ _).trans h1
  have h4 : K ≤ x := (le_max_right _ _).trans h1
  have h5 : x ^ 2 ≤ M ^ (1 / 40 : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
  have h6 : K ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc K * Real.exp (4 * x) ^ 2 ≤ Real.exp x * Real.exp (4 * x) ^ 2 := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = Real.exp (9 * x) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-! ### The points of a cluster -/

section geo
variable {P : CalcParam} {𝒟 : OpData P}

theorem n₀_le (P : CalcParam) : 2 * P.Y / P.m ≤ P.n₀ := Nat.le_ceil _

theorem Y_pos (P : CalcParam) : 0 < P.Y := P.m_pos.trans_le P.Y_large

theorem blk_cases {L : ℝ} {n : ℕ} {z : Fin n → Plane} {F : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (h : 𝒟.blk L z F l ≠ 0) :
    Room P.m P.Y (1 / 7) l ∧ (∀ i, 𝒟.ρ (l i) ≠ 0) ∧ F (fun i => ptAt (z i) L (l i)) ≠ 0 := by
  unfold OpData.blk at h
  have h1 := left_ne_zero_of_mul h
  have h2 : 𝒟.χ n l * ∏ i, 𝒟.ρ (l i) ≠ 0 := by exact_mod_cast h1
  refine ⟨by_contra fun hc => left_ne_zero_of_mul h2 (𝒟.χ_zero n l hc), fun i => ?_, right_ne_zero_of_mul h⟩
  exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h2) i (Finset.mem_univ i)

theorem room_wider {r r' : ℝ} (hr : r ≤ r') (hr' : r' ≤ 1) {n : ℕ} {l : Fin n → Pt} (h : Room P.m P.Y r l) : Room P.m P.Y r' l := by
  have hm := P.m_pos.le
  have hY := (Y_pos P).le
  refine ⟨fun c => ⟨lt_of_le_of_lt (by nlinarith) (h.1 c).1, lt_of_lt_of_le (h.1 c).2 ?_⟩, lt_of_lt_of_le h.2 (by nlinarith)⟩
  have : 0 ≤ (l c).1 := le_trans (by nlinarith) (h.1 c).1.le
  nlinarith

/-- The bound for the number of points. -/
theorem card_room {n : ℕ} {l : Fin n → Pt} (h : Room P.m P.Y (1 / 6) l) : n ≤ P.n₀ := by
  have hm := P.m_pos
  have hY := Y_pos P
  have h1 : (n : ℝ) * ((1 - 1 / 6) * P.m) ≤ ∑ c, (l c).1 := by
    have : ∑ _c : Fin n, (1 - 1 / 6) * P.m ≤ ∑ c, (l c).1 := Finset.sum_le_sum fun c _ => (h.1 c).1.le
    simpa using this
  have h2 := h.2
  have h3 : (n : ℝ) ≤ P.n₀ := by
    refine le_trans ?_ (n₀_le P)
    rw [le_div_iff₀ hm]; nlinarith
  exact_mod_cast h3

/-- A cluster is near the base point of its cell. -/
theorem dist_pt {L : ℝ} (hL : 0 ≤ L) (z : Plane) (l : Pt) (hE : (1 - 1 / 7) * P.m < l.1) (hρ : 𝒟.ρ l ≠ 0) : dist (toPlane (ptAt z L l).2.2) z ≤ 7 / 6 * (𝒟.κ / P.m) * L := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hE0 : 0 < l.1 := lt_trans (by nlinarith) hE
  have hk := (𝒟.ρ_zero l hρ).2.2.2
  have hc : L / l.1 ≤ 7 / 6 * L / P.m := by
    rw [div_le_div_iff₀ hE0 hm]
    nlinarith
  have hc0 : 0 ≤ L / l.1 := by positivity
  have key : ∀ i, |(L / l.1) * l.2.2 i| ≤ 7 / 6 * (𝒟.κ / P.m) * L := fun i => by
    rw [abs_mul, abs_of_nonneg hc0]
    have h1 : |l.2.2 i| ≤ 𝒟.κ := (PiLp.norm_apply_le l.2.2 i).trans hk
    calc L / l.1 * |l.2.2 i| ≤ (7 / 6 * L / P.m) * 𝒟.κ := mul_le_mul hc h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · have : (toPlane (ptAt z L l).2.2).1 - z.1 = (L / l.1) * l.2.2 0 := by simp [toPlane, ptAt]
    rw [this]; exact key 0
  · have : (toPlane (ptAt z L l).2.2).2 - z.2 = (L / l.1) * l.2.2 1 := by simp [toPlane, ptAt]
    rw [this]; exact key 1

theorem mem_near' {L : ℝ} {j : ℕ} {ι : Type} [Fintype ι] {B : Set (ι × Plane)} {p : ι × (𝒟.grid L j).Z} (h : p ∈ 𝒟.near L j B) : ∃ x ∈ (𝒟.grid L j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) B := by
  classical
  unfold OpData.near at h
  split_ifs at h with hc
  · exact ((Set.Finite.mem_toFinset hc).1 h).2
  · exact absurd h (Finset.notMem_empty _)

/-- The sources of a function `blk` at the cells near a region, for the cells of the scale `M` and an operator of the scale `R ≥ M`. -/
theorem blk_source {M R : ℝ} (hM : 0 < M) (hR : M ≤ R) {j : ℕ} {I J : Idx} {B : Reg I} {Ψ : Sym I J} {w : I.W} {z : J.W} {n : ℕ} {o : Fin n → I.ι w} {c : Fin n → (𝒟.grid M j).Z} {t : Fin n → J.ι z} {l : Fin n → Pt}
    (ho : ∀ i, (o i, c i) ∈ 𝒟.near M j (B w)) (hl : 𝒟.blk R (fun i => (𝒟.grid M j).z (c i)) (Ψ w z n o t) l ≠ 0) :
    ∃ l' : Fin n → Pt, Room P.m P.Y (1 / 6) l' ∧ Ψ w z n o t l' ≠ 0 ∧ InReg (nbhd (𝒟.reach * R) (B w)) o l' ∧ ∀ i, dist (toPlane (l' i).2.2) ((𝒟.grid M j).z (c i)) ≤ 7 / 6 * (𝒟.κ / P.m) * R := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  have hR0 : 0 < R := hM.trans_le hR
  obtain ⟨h1, h2, h3⟩ := blk_cases hl
  have hd : ∀ i, dist (toPlane (ptAt ((𝒟.grid M j).z (c i)) R (l i)).2.2) ((𝒟.grid M j).z (c i)) ≤ 7 / 6 * (𝒟.κ / P.m) * R := fun i => dist_pt hR0.le _ _ (h1.1 i).1 (h2 i)
  refine ⟨fun i => ptAt ((𝒟.grid M j).z (c i)) R (l i), room_wider (by norm_num) (by norm_num) h1, h3, fun i => ?_, hd⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_near' (ho i)
  refine ⟨y, hy, ?_⟩
  have h4 : dist x ((𝒟.grid M j).z (c i)) ≤ 𝒟.ε₁ * M / 2 := by
    have h5 : dist x ((𝒟.grid M j).z (c i)) ≤ 𝒟.ε₁ * M / 2 - 1 * M ^ (7 / 20 : ℝ) := hx
    have : 0 ≤ M ^ (7 / 20 : ℝ) := by positivity
    linarith
  have h5 := dist_triangle4 (toPlane (ptAt ((𝒟.grid M j).z (c i)) R (l i)).2.2) ((𝒟.grid M j).z (c i)) x y
  rw [dist_comm ((𝒟.grid M j).z (c i)) x] at h5
  have h6 := hd i
  simp only at hxy
  have e : 𝒟.reach * R = 10 * (𝒟.ε₁ * R) + 10 * (𝒟.κ * R) + 10 * (𝒟.κ / P.m * R) := by unfold OpData.reach; ring
  have h7 : 0 ≤ 𝒟.κ / P.m * R := by positivity
  have h8 : 0 ≤ 𝒟.κ * R := by positivity
  have h9 : 0 ≤ 𝒟.ε₁ * M := by positivity
  have h10 : 𝒟.ε₁ * M ≤ 𝒟.ε₁ * R := mul_le_mul_of_nonneg_left hR hε.le
  change dist _ _ ≤ _
  rw [e]
  linarith

end geo

/-- **Short lists of new cells**, for the cells of the scale `M` and an operator of the scale `R`. -/
theorem exists_tgt {P : CalcParam} (𝒟 : OpData P) : ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ (R : ℝ) (I J : Idx) (B : Reg I) (Ψ : Sym I J) (j : ℕ), M ≤ R → R ≤ 2 * M →
    (∀ w z n o t l, Ψ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t) → Tame P 𝒟.reach R B Ψ → ∃ ℳ : Lists (𝒟.grid M j) J, Short M ℳ ∧ Reach 𝒟 (𝒟.grid M j) R (nearL 𝒟 M j B) ℳ Ψ := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  set K₁ : ℝ := 1 / 𝒟.ε₁ + 7 / 3 * (𝒟.κ / P.m) / 𝒟.ε₁ with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  obtain ⟨M₀, h₀⟩ := eventually_atTop.1 ((short_num (P.n₀ * (2 * K₁ + 3) ^ 2)).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨M₀, fun M hM R I J B Ψ j hMR hRM hocc hT => ?_⟩
  obtain ⟨hs, hM1⟩ := h₀ M hM
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨ζ, hζ⟩ := hT
  set ρ₀ : ℝ := Real.exp (3 * R ^ (1 / 100 : ℝ)) + 7 / 6 * (𝒟.κ / P.m) * R with hρ₀
  have hρ0 : 0 ≤ ρ₀ := by positivity
  set X := Real.exp (4 * M ^ (1 / 100 : ℝ)) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hbound : 2 * ρ₀ / (𝒟.ε₁ * M) + 3 ≤ (2 * K₁ + 3) * X := by
    have h1 : R ^ (1 / 100 : ℝ) ≤ 4 / 3 * M ^ (1 / 100 : ℝ) := by
      calc R ^ (1 / 100 : ℝ) ≤ (2 * M) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow hR0.le hRM (by norm_num)
        _ = 2 ^ (1 / 100 : ℝ) * M ^ (1 / 100 : ℝ) := Real.mul_rpow (by norm_num) hM0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right two_rpow_hundredth (by positivity)
    have h2 : Real.exp (3 * R ^ (1 / 100 : ℝ)) ≤ X := Real.exp_le_exp.2 (by linarith)
    have h3 : 0 ≤ 𝒟.κ / P.m := by positivity
    have h4 : ρ₀ ≤ K₁ * X * (𝒟.ε₁ * M) := by
      have e : K₁ * X * (𝒟.ε₁ * M) = X * M + 7 / 3 * (𝒟.κ / P.m) * (X * M) := by rw [hK₁]; field_simp
      rw [e]
      have h5 : X ≤ X * M := le_mul_of_one_le_right (by positivity) hM1
      have h6 : M ≤ X * M := le_mul_of_one_le_left hM0.le hX1
      have h7 : 7 / 6 * (𝒟.κ / P.m) * R ≤ 7 / 3 * (𝒟.κ / P.m) * (X * M) := by
        calc 7 / 6 * (𝒟.κ / P.m) * R ≤ 7 / 6 * (𝒟.κ / P.m) * (2 * (X * M)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      linarith
    have h8 : 2 * ρ₀ / (𝒟.ε₁ * M) ≤ 2 * K₁ * X := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have key : ∀ z, ∃ F : Finset (J.ι z × (𝒟.grid M j).Z), (∀ i c, dist ((𝒟.grid M j).z c) (ζ z i) ≤ ρ₀ → (i, c) ∈ F) ∧ (F.card : ℝ) ≤ Fintype.card (J.ι z) * (2 * ρ₀ / (𝒟.ε₁ * M) + 3) ^ 2 :=
    fun z => centres_fin _ _ (by positivity) hρ0 (ζ z)
  choose F hF hFc using key
  classical
  refine ⟨fun z => if Fintype.card (J.ι z) ≤ P.n₀ then F z else ∅, fun z => ?_, fun w z n o c t l ho hl i => ?_⟩
  · simp only
    split_ifs with hz
    · refine (hFc z).trans (le_trans ?_ hs)
      have h1 : (Fintype.card (J.ι z) : ℝ) ≤ P.n₀ := by exact_mod_cast hz
      have h2 : (2 * ρ₀ / (𝒟.ε₁ * M) + 3) ^ 2 ≤ ((2 * K₁ + 3) * X) ^ 2 := pow_le_pow_left₀ (by positivity) hbound 2
      calc _ ≤ (P.n₀ : ℝ) * ((2 * K₁ + 3) * X) ^ 2 := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
        _ = _ := by ring
    · simp only [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le
  · obtain ⟨l', h1, h2, h3, h4⟩ := blk_source hM0 hMR ho hl
    have hz : Fintype.card (J.ι z) ≤ P.n₀ := by
      have h5 := Fintype.card_le_of_surjective t (hocc w z n o t l' h2).2
      rw [Fintype.card_fin] at h5
      exact h5.trans (card_room h1)
    simp only [hz, ite_true]
    refine hF z _ _ ?_
    have h5 := hζ w z n o t l' h1 h2 h3 i
    have h6 := dist_triangle ((𝒟.grid M j).z (c i)) (toPlane (l' i).2.2) (ζ z (t i))
    have h7 := h4 i
    rw [dist_comm] at h7
    linarith

end Scales

end IsingCompleteness
