-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Frame

/-!
# The operators of the calculus

For a cutting `𝒯` of the plane and a labelled symbol `Ψ` the operator `opCut 𝒯 L 𝒩 Ψ` takes the parts of a vector in the cells, applies to the part in the cells `c 1, …, c n` the quantized function `Ψ(old factors, new factors, ·)` of the generators of the `n` clusters, with
base points in the cells, and puts the result together in the new factors. The product maps occur with their adjoints, so for a fixed cutting the adjoint of the operator of `Ψ` is the operator of the adjoint symbol, exactly. The operator `opGrid` of the calculus first writes a
vector as a sum of vectors that are good for one of finitely many grids each.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Quantized functions of the generators of `n` clusters -/

/-- The phase of the motions `a` at the values `l = (E, p, k)` of the generators `H`, `P`, `(K - z H) / L`. -/
noncomputable def phase {ν : Type} [Fintype ν] (l : ν → Pt) (a : ν → Vec3 × (ℝ × ℝ)) : ℝ :=
  ∑ i, ((l i).1 * (a i).1.2.2 - (l i).2.1 0 * (a i).1.1 - (l i).2.1 1 * (a i).1.2.1 + (l i).2.2 0 * (a i).2.1 + (l i).2.2 1 * (a i).2.2)

/-- The density `F̂` with `F(l) = ∫ F̂(a) e^{i phase l a} da`. -/
noncomputable def hatF {ν : Type} [Fintype ν] (F : (ν → Pt) → ℂ) (a : ν → Vec3 × (ℝ × ℝ)) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹ * ∫ l : ν → Pt, F l * Complex.exp (-(Complex.I * (phase l a : ℂ)))

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The motions of `n` clusters with the base points `z`. -/
noncomputable def ScalingLimit.expoN {ν : Type} [Fintype ν] (z : ν → Plane) (L : ℝ) (a : ν → Vec3 × (ℝ × ℝ)) : T.HH ν →L[ℂ] T.HH ν := HT.map fun i => T.expo (z i) L (a i)

/-- **The quantized function** `∫ F̂(a) e^{i phase(H, P, (K - z H)/L; a)} da`. -/
noncomputable def ScalingLimit.quant {ν : Type} [Fintype ν] (z : ν → Plane) (L : ℝ) (F : (ν → Pt) → ℂ) : T.HH ν →L[ℂ] T.HH ν := by
  classical exact if h : ∃ A : T.HH ν →L[ℂ] T.HH ν, ∀ x, A x = ∫ a, hatF F a • T.expoN z L a x then h.choose else 0

end

/-! ### The cutoffs -/

/-- The choices in the construction: the side `ε₁ L` of the grids, the reach `κ L` of a cluster from the base point of its cell, and cutoffs. -/
structure OpData (P : CalcParam) where
  ε₁ : ℝ
  κ : ℝ
  /-- a smooth function of the energies and momenta: one on the spectrum with a little room, zero outside of the domain of the symbols -/
  χ : ∀ n : ℕ, (Fin n → Pt) → ℝ
  /-- a smooth function of the variables of one cluster -/
  ρ : Pt → ℝ
  /-- the cutoff of the total energy -/
  φ : ℝ → ℝ
  ε₁_pos : 0 < ε₁
  κ_pos : 0 < κ
  /-- all clusters with base points in cells of a small set are close to each other in comparison with `ε₀` -/
  small : 100 * (ε₁ + κ * (1 + 1 / P.m)) ≤ P.ε₀
  χ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)
  χ_range : ∀ n l, 0 ≤ χ n l ∧ χ n l ≤ 1
  χ_perm : ∀ n (π : Equiv.Perm (Fin n)) (l : Fin n → Pt), χ n (l ∘ π) = χ n l
  χ_pos : ∀ n (l : Fin n → Pt) (k : Fin n → Graf.V2), χ n (fun i => ((l i).1, (l i).2.1, k i)) = χ n l
  χ_one : ∀ n l, Room P.m P.Y (1 / 8) l → χ n l = 1
  χ_zero : ∀ n l, ¬ Room P.m P.Y (1 / 7) l → χ n l = 0
  ρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ
  ρ_range : ∀ l, 0 ≤ ρ l ∧ ρ l ≤ 1
  ρ_one : ∀ l, P.m / 4 ≤ l.1 → l.1 ≤ 4 * P.Y → ‖l.2.1‖ ≤ 4 * P.Y → ‖l.2.2‖ ≤ κ / 2 → ρ l = 1
  ρ_zero : ∀ l, ρ l ≠ 0 → P.m / 8 ≤ l.1 ∧ l.1 ≤ 8 * P.Y ∧ ‖l.2.1‖ ≤ 8 * P.Y ∧ ‖l.2.2‖ ≤ κ
  φ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  φ_range : ∀ E, 0 ≤ φ E ∧ φ E ≤ 1
  φ_gevrey : ∃ Λ, φ ∈ Gevrey Λ (P.m / 4) (21 / 20 * P.Y)
  φ_one : ∀ E, P.m / 2 ≤ E → E ≤ 41 / 40 * P.Y → φ E = 1
  /-- the narrower cutoff of the first step: the parts of a state after the first step, whose energies are a little larger, still have energies below `81 / 80 P.Y` -/
  φ₁ : ℝ → ℝ
  φ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₁
  φ₁_range : ∀ E, 0 ≤ φ₁ E ∧ φ₁ E ≤ 1
  φ₁_gevrey : ∃ Λ, φ₁ ∈ Gevrey Λ (P.m / 4) (101 / 100 * P.Y)
  φ₁_one : ∀ E, P.m / 2 ≤ E → E ≤ 201 / 200 * P.Y → φ₁ E = 1

/-- The smooth function `χ` of the energies and momenta. -/
private noncomputable def chiF (m Y : ℝ) (n : ℕ) (l : Fin n → Pt) : ℝ :=
  (∏ c, (Real.smoothTransition (56 / m * ((l c).1 - 6 / 7 * m)) * Real.smoothTransition ((64 / 49 * (l c).1 ^ 2 - ‖(l c).2.1‖ ^ 2) / ((64 / 49 - 81 / 64) * (6 / 7 * m) ^ 2)))) *
    Real.smoothTransition (56 / Y * (8 / 7 * Y - ∑ c, (l c).1))

/-- For every small `κ` there are such cutoffs. `ε₁` is any smaller number: the reach of a state on a cell of side `ε₁ L` is at most `C₁ ε₁ L`, so `κ` is a large multiple of `ε₁`. -/
theorem exists_opData (P : CalcParam) (ε₁ κ : ℝ) (hε : 0 < ε₁) (hκ : 0 < κ) (h : 100 * (ε₁ + κ * (1 + 1 / P.m)) ≤ P.ε₀) : ∃ 𝒟 : OpData P, 𝒟.ε₁ = ε₁ ∧ 𝒟.κ = κ := by
  have hm := P.m_pos
  have hY : 0 < P.Y := hm.trans_le P.Y_large
  have hmY := P.Y_large
  obtain ⟨A, F, -, hF, hF01, hF1⟩ := exists_gevrey_cutoff (P.m / 4) (P.m / 2) (41 / 40 * P.Y) (21 / 20 * P.Y) (by linarith) (by linarith) (by linarith)
  obtain ⟨A₁, F₁, -, hF₁, hF₁01, hF₁1⟩ := exists_gevrey_cutoff (P.m / 4) (P.m / 2) (201 / 200 * P.Y) (101 / 100 * P.Y) (by linarith) (by linarith) (by linarith)
  obtain ⟨A₂, G, -, hG, hG01, hG1⟩ := exists_gevrey_cutoff (P.m / 8) (P.m / 4) (4 * P.Y) (8 * P.Y) (by linarith) (by linarith) (by linarith)
  let b₁ : ContDiffBump (0 : Graf.V2) := ⟨4 * P.Y, 8 * P.Y, by linarith, by linarith⟩
  let b₂ : ContDiffBump (0 : Graf.V2) := ⟨κ / 2, κ, by linarith, by linarith⟩
  have hχ0 : ∀ n l, 0 ≤ chiF P.m P.Y n l := fun n l =>
    mul_nonneg (Finset.prod_nonneg fun c _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)
  refine ⟨{
    ε₁ := ε₁, κ := κ, χ := chiF P.m P.Y, ρ := fun l => G l.1 * b₁ l.2.1 * b₂ l.2.2, φ := F, φ₁ := F₁, ε₁_pos := hε, κ_pos := hκ, small := h,
    χ_smooth := fun n => ?_, χ_range := fun n l => ⟨hχ0 n l, ?_⟩, χ_perm := fun n π l => ?_, χ_pos := fun n l k => rfl, χ_one := fun n l hl => ?_, χ_zero := fun n l hl => ?_,
    ρ_smooth := ?_, ρ_range := fun l => ?_, ρ_one := fun l h1 h2 h3 h4 => ?_, ρ_zero := fun l h0 => ?_, φ_smooth := hF.1, φ_range := hF01, φ_gevrey := ⟨A, hF⟩, φ_one := fun E h1 h2 => hF1 E ⟨h1, h2⟩,
    φ₁_smooth := hF₁.1, φ₁_range := hF₁01, φ₁_gevrey := ⟨A₁, hF₁⟩, φ₁_one := fun E h1 h2 => hF₁1 E ⟨h1, h2⟩ }, rfl, rfl⟩
  · unfold chiF
    refine ContDiff.mul (contDiff_prod fun c _ => ContDiff.mul (Real.smoothTransition.contDiff.comp ?_) (Real.smoothTransition.contDiff.comp ?_)) (Real.smoothTransition.contDiff.comp ?_)
    · fun_prop
    · have h1 : ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => ‖(l c).2.1‖ ^ 2 := ContDiff.norm_sq ℝ (by fun_prop)
      exact (ContDiff.sub (by fun_prop) h1).div_const _
    · fun_prop
  · exact mul_le_one₀ (Finset.prod_le_one₀ (fun c _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      fun c _ => mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · unfold chiF
    rw [← Equiv.sum_comp π fun c => (l c).1, ← Equiv.prod_comp π fun c => Real.smoothTransition (56 / P.m * ((l c).1 - 6 / 7 * P.m)) *
      Real.smoothTransition ((64 / 49 * (l c).1 ^ 2 - ‖(l c).2.1‖ ^ 2) / ((64 / 49 - 81 / 64) * (6 / 7 * P.m) ^ 2))]
    rfl
  · obtain ⟨h1, h2⟩ := hl
    unfold chiF
    rw [Finset.prod_eq_one fun c _ => ?_, one_mul]
    · refine Real.smoothTransition.one_of_one_le ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hY]
      linarith
    · obtain ⟨h3, h4⟩ := h1 c
      have hE : 0 < (l c).1 := lt_trans (by linarith) h3
      rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
      · rw [le_div_iff₀ (by positivity)]
        have h5 : ‖(l c).2.1‖ ^ 2 ≤ ((1 + 1 / 8) * (l c).1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4.le 2
        have h6 : (6 / 7 * P.m) ^ 2 ≤ (l c).1 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        linarith
  · unfold chiF
    by_cases h2 : ∑ c, (l c).1 < (1 + 1 / 7) * P.Y
    · have h3 : ∃ c, ¬ ((1 - 1 / 7) * P.m < (l c).1 ∧ ‖(l c).2.1‖ < (1 + 1 / 7) * (l c).1) := by
        by_contra hne
        push Not at hne
        exact hl ⟨hne, h2⟩
      obtain ⟨c, hc⟩ := h3
      rw [Finset.prod_eq_zero (Finset.mem_univ c), zero_mul]
      by_cases h4 : (1 - 1 / 7) * P.m < (l c).1
      · have h5 := not_lt.1 fun g => hc ⟨h4, g⟩
        have hE : 0 < (l c).1 := lt_trans (by linarith) h4
        rw [Real.smoothTransition.zero_of_nonpos (x := (_ - _) / _), mul_zero]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have h6 := pow_le_pow_left₀ (by positivity) h5 2
        nlinarith
      · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.1 h4])
    · rw [Real.smoothTransition.zero_of_nonpos (x := 56 / P.Y * _), mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.1 h2])
  · exact ((hG.1.comp contDiff_fst).mul (b₁.contDiff.comp (contDiff_fst.comp contDiff_snd))).mul (b₂.contDiff.comp (contDiff_snd.comp contDiff_snd))
  · exact ⟨mul_nonneg (mul_nonneg (hG01 _).1 b₁.nonneg) b₂.nonneg, mul_le_one₀ (mul_le_one₀ (hG01 _).2 b₁.nonneg b₁.le_one) b₂.nonneg b₂.le_one⟩
  · change G l.1 * b₁ l.2.1 * b₂ l.2.2 = 1
    rw [hG1 _ ⟨h1, h2⟩, b₁.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff]), b₂.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff]), one_mul, one_mul]
  · have h1 : G l.1 ≠ 0 := fun e => h0 (by simp [e])
    have h2 : b₁ l.2.1 ≠ 0 := fun e => h0 (by simp [e])
    have h3 : b₂ l.2.2 ≠ 0 := fun e => h0 (by simp [e])
    have h4 := hG.2.1 (subset_tsupport _ h1)
    have h5 : l.2.1 ∈ Metric.ball (0 : Graf.V2) b₁.rOut := by rw [← b₁.support_eq]; exact h2
    have h6 : l.2.2 ∈ Metric.ball (0 : Graf.V2) b₂.rOut := by rw [← b₂.support_eq]; exact h3
    exact ⟨h4.1, h4.2, (mem_ball_zero_iff.1 h5).le, (mem_ball_zero_iff.1 h6).le⟩

/-- The largest number of clusters. -/
noncomputable def CalcParam.n₀ (P : CalcParam) : ℕ := ⌈2 * P.Y / P.m⌉₊

/-- The position of a cluster: `x = z + L k / E`. -/
noncomputable def ptAt (z : Plane) (L : ℝ) (l : Pt) : Pt := (l.1, l.2.1, !₂[z.1, z.2] + (L / l.1) • l.2.2)

/-- The function that is quantized for clusters with the base points `z`, the old factors `o` and the new factors `t`. -/
noncomputable def OpData.blk {P : CalcParam} (𝒟 : OpData P) (L : ℝ) {n : ℕ} (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : ℂ :=
  ((𝒟.χ n l * ∏ i, 𝒟.ρ (l i) : ℝ) : ℂ) * F fun i => ptAt (z i) L (l i)

/-! ### The operators for one cutting -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The operator from the component `w` to the component `z`: the sum over the cells and over the new factors. `𝒩` and `𝒩'` are finite lists of pairs (factor, cell): the old points lie in the cells `𝒩` and the new ones in the cells `𝒩'`. So the adjoint is of the same form. -/
noncomputable def entry (𝒯 : Cutting) (L : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ] (𝒩 : Finset (ι × 𝒯.Z)) (𝒩' : Finset (κ × 𝒯.Z)) (Ψ : ∀ n : ℕ, (Fin n → ι) → (Fin n → κ) → (Fin n → Pt) → ℂ) : T.HH ι →L[ℂ] T.HH κ := by
  classical exact ∑ n : Fin (P.n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ∑ t : Fin n → κ, if ∀ i, (t i, (p.1 i).2) ∈ 𝒩' then
    (Em.readH t p.cell).comp ((T.quant p.base L (𝒟.blk L p.base (Ψ n p.fac t))).comp (Em.part p.fac p.cell)) else 0

/-- The operator of a matrix of operators between the components; zero if the matrix does not define a bounded operator. -/
noncomputable def matOp (T : ScalingLimit S) {I J : Idx} (M : ∀ (w : I.W) (z : J.W), T.HH (I.ι w) →L[ℂ] T.HH (J.ι z)) : T.Fam I →L[ℂ] T.Fam J := by
  classical exact if h : ∃ A : T.Fam I →L[ℂ] T.Fam J, ∀ v z, (Summable fun w => M w z (v w)) ∧ A v z = ∑' w, M w z (v w) then h.choose else 0

/-- The first and the last step of every operator: the cutoff of the energy and the projection to occupied vectors. -/
noncomputable def OpData.ends (T : ScalingLimit S) (ι : Type) [Fintype ι] : T.HH ι →L[ℂ] T.HH ι := (T.ecut 𝒟.φ ι).comp T.occ

/-- **The operator of the symbol `Ψ` for the cutting `𝒯`**, with the finite lists of old cells `𝒩 w` for the component `w` and of new cells `𝒩' z` for the component `z`. -/
noncomputable def opCut (𝒯 : Cutting) (L : ℝ) {I J : Idx} (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (Ψ : Sym I J) : T.Fam I →L[ℂ] T.Fam J :=
  matOp T fun w z => (𝒟.ends T (J.ι z)).comp ((entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) fun n o t l => Ψ w z n o t l).comp (𝒟.ends T (I.ι w)))

/-- The new cells that can be reached from the old cells `𝒩`; empty if they are infinitely many. -/
noncomputable def reachL (𝒟 : OpData P) (𝒯 : Cutting) (L : ℝ) {I J : Idx} (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (Ψ : Sym I J) (z : J.W) : Finset (J.ι z × 𝒯.Z) := by
  classical exact if h : {x : J.ι z × 𝒯.Z | ∃ (w : I.W) (n : ℕ) (o : Fin n → I.ι w) (c : Fin n → 𝒯.Z) (t : Fin n → J.ι z) (l : Fin n → Pt), (∀ i, (o i, c i) ∈ 𝒩 w) ∧ 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) l ≠ 0 ∧ ∃ i, x = (t i, c i)}.Finite then h.toFinset else ∅

/-! ### The grids -/

/-- The number of the grids. -/
noncomputable def CalcParam.grids (P : CalcParam) : ℕ := 2 * P.n₀ + 3

/-- The grids of side `ε₁ L`; the lines of different grids are far from each other. The cells are the points of the tiles at distance at least `a L^{7/20}` from the lines. -/
noncomputable def OpData.gridW (a L : ℝ) (j : ℕ) : Cutting :=
  gridCut (𝒟.ε₁ * L) (a * L ^ (7 / 20 : ℝ)) (𝒟.ε₁ * L * j / P.grids, 𝒟.ε₁ * L * j / P.grids)

/-- The grids whose cells are used in the operators. -/
noncomputable def OpData.grid (L : ℝ) (j : ℕ) : Cutting := 𝒟.gridW 1 L j

/-- The reach of the operators in units of the scale: twice the radius of a cell, the reach of a cluster from its base point, and some room. -/
noncomputable def OpData.reach : ℝ := 10 * (𝒟.ε₁ + 𝒟.κ * (1 + 1 / P.m))

/-- The factors and tiles that meet the neighborhood of radius `ε₁ L` of the region; none if there are more factors than clusters can have, because then the first step gives zero. -/
noncomputable def OpData.near (L : ℝ) (j : ℕ) {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : Finset (ι × (𝒟.grid L j).Z) := by
  classical exact if h : {c : ι × (𝒟.grid L j).Z | Fintype.card ι ≤ P.n₀ ∧ ∃ x : Plane, x ∈ (𝒟.grid L j).D c.2 ∧ (c.1, x) ∈ nbhd (𝒟.ε₁ * L) B}.Finite then h.toFinset else ∅

/-- The part of a vector that is good for the grid `j`: `E_{G_j} (1 - E_{G_{j-1}}) ⋯ (1 - E_{G_0})` and a cutoff of the energy. Here the cells have a collar of twice the width, so that the result lives on the cells of `grid` with a margin. -/
noncomputable def OpData.good (L : ℝ) (j : ℕ) (ι : Type) [Fintype ι] : T.HH ι →L[ℂ] T.HH ι :=
  (𝒟.ends T ι).comp ((Em.back ι).comp ((S.KE ω ((𝒟.gridW 2 L j).all ι)).comp ((((List.range j).map fun i => (1 - S.KE ω ((𝒟.gridW 2 L i).all ι) : S.KK ω ι →L[ℂ] S.KK ω ι)).reverse.prod).comp
    (Em.emb ι).toContinuousLinearMap)))

/-- **The first step** of every operator: `φ₁(H) E_B` and the projection to occupied vectors. It turns every vector into a state near `B`. -/
noncomputable def OpData.first {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : T.HH ι →L[ℂ] T.HH ι :=
  T.occ.comp ((T.ecut 𝒟.φ₁ ι).comp ((Em.back ι).comp ((S.KE ω B).comp (Em.emb ι).toContinuousLinearMap)))

/-- The sum over the grids, for states near `B`. -/
noncomputable def opSum (L : ℝ) {I J : Idx} (B : Reg I) (Ψ : Sym I J) : T.Fam I →L[ℂ] T.Fam J :=
  ∑ j ∈ Finset.range P.grids, (opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (reachL 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) Ψ) Ψ).comp (famMap T fun w => 𝒟.good Em L j (I.ι w))

/-- **The operator of the calculus.** -/
noncomputable def opGrid (L : ℝ) {I J : Idx} (B : Reg I) (Ψ : Sym I J) : T.Fam I →L[ℂ] T.Fam J := (opSum Em 𝒟 L B Ψ).comp (famMap T fun w => 𝒟.first Em (B w))

end

end IsingCompleteness
