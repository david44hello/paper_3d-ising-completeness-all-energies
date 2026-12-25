-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoRow

/-!
# Two cuttings: the cells of a refinement

`𝒯₁` refines `𝒯` by the map `θ` of the names of the cells. A name `p` of `𝒯` and a name `s` of `𝒯₁` with the factors `Fin n`, whose cells lie in the cells of `p`, give a name `p ∘ s` of `𝒯₁`.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section
variable {𝒯 𝒯₁ : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n n' : ℕ}

/-- The points in the cells of a list at distance at least `r` from the complement of their cell. -/
def inn (𝒯 : Cutting) {ι : Type} (𝒩 : Finset (ι × 𝒯.Z)) (r : ℝ) : Set (ι × Plane) := {x | ∃ c, (x.1, c) ∈ 𝒩 ∧ ∀ y, dist x.2 y ≤ r → y ∈ 𝒯.D c}

theorem inn_mono {𝒩₁ : Finset (ι × 𝒯.Z)} {r r' : ℝ} (h : r' ≤ r) : inn 𝒯 𝒩₁ r ⊆ inn 𝒯 𝒩₁ r' := fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun y hy => h2 y (hy.trans h)⟩

theorem inn_nbhd {𝒩₁ : Finset (ι × 𝒯.Z)} {r s : ℝ} : nbhd s (inn 𝒯 𝒩₁ r) ⊆ inn 𝒯 𝒩₁ (r - s) := by
  rintro x ⟨y, ⟨c, h1, h2⟩, h3⟩
  refine ⟨c, h1, fun u hu => h2 u ?_⟩
  have h4 := dist_triangle y x.2 u
  rw [dist_comm y x.2] at h4
  simp only
  linarith

/-- Few balls cover the lift of the cells of a list. -/
theorem covered_inn {ν : Type} [Fintype ν] (β : ν → ι) {𝒩₁ : Finset (ι × 𝒯.Z)} {s d r : ℝ} (hr : 0 ≤ r) (h : 𝒯.Fits s d) : ∃ P : ℕ, Covered P (liftReg β (inn 𝒯 𝒩₁ r)) ∧ (P : ℝ) ≤ 25 * (1 + max s 1) ^ 2 * (Fintype.card ν * 𝒩₁.card) := by
  obtain ⟨P, h1, h2⟩ := covered_balls (fun j : ν × 𝒩₁ => 𝒯.z j.2.1.2) (max s 1) (le_max_right _ _)
  rw [Fintype.card_prod, Fintype.card_coe] at h2
  refine ⟨P, covered_mono ?_ (Clus.Covered.img h1 Prod.fst), by exact_mod_cast h2⟩
  rintro x ⟨c, hc, hx⟩
  have h1 : dist x.2 (𝒯.z c) ≤ s := h.small c (hx x.2 (by rw [dist_self]; exact hr))
  exact ⟨(x.1, ⟨(β x.1, c), hc⟩), rfl, show dist x.2 (𝒯.z c) ≤ max s 1 from h1.trans (le_max_left s 1)⟩

/-- The numbers of balls, for lists with at most `e^{2 L^{1/40}}` members. -/
theorem tw_ev_cover (N ε : ℝ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ N * (25 * (1 + max (ε * L) 1) ^ 2) * (4 * L) ^ 4 ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
  filter_upwards [ev_dom (|N| + 2 * |ε| + 40) (1 / 40) 0 le_rfl (by norm_num)] with L h
  have hL : 1 ≤ L := h.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have h1 := h.2
  rw [Real.rpow_zero] at h1
  refine ⟨hL, ?_⟩
  have h2 : 1 + max (ε * L) 1 ≤ Real.exp (|ε| + 2 + Real.log L) := by
    have h3 : max (ε * L) 1 ≤ (|ε| + 1) * L := max_le (by nlinarith [le_abs_self ε]) (by nlinarith [abs_nonneg ε])
    rw [Real.exp_add, Real.exp_log hL0]
    calc 1 + max (ε * L) 1 ≤ (|ε| + 2 + 1) * L := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hL0.le
  have h4 : (4 : ℝ) * L ≤ Real.exp (3 + Real.log L) := by
    rw [Real.exp_add, Real.exp_log hL0]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (3 : ℝ)]) hL0.le
  have h5 : 0 ≤ 1 + max (ε * L) 1 := by have := le_max_right (ε * L) 1; linarith
  calc _ ≤ Real.exp |N| * (Real.exp 24 * Real.exp (|ε| + 2 + Real.log L) ^ 2) * Real.exp (3 + Real.log L) ^ 4 := by
        gcongr
        · exact le_exp_abs N
        · linarith [Real.add_one_le_exp (24 : ℝ)]
    _ = Real.exp (|N| + (24 + 2 * (|ε| + 2 + Real.log L)) + 4 * (3 + Real.log L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h6 : (|N| + 2 * |ε| + 40) * (1 + Real.log L + 1) = 2 * (|N| + 2 * |ε| + 40) + (|N| * Real.log L + 2 * (|ε| * Real.log L) + 40 * Real.log L) := by ring
        have h7 := mul_nonneg (abs_nonneg N) hlog
        have h8 := mul_nonneg (abs_nonneg ε) hlog
        have h9 : |N| + 2 * |ε| + 40 + 40 * Real.log L ≤ L ^ (1 / 40 : ℝ) := by
          refine le_trans ?_ h1
          rw [h6]; linarith [abs_nonneg N, abs_nonneg ε]
        linarith

/-- The map `θ` of the names sends every cell of `𝒯₁` to a cell of `𝒯` that contains it. -/
def Refines (𝒯₁ 𝒯 : Cutting) (θ : 𝒯₁.Z → 𝒯.Z) : Prop := ∀ d, 𝒯₁.D d ⊆ 𝒯.D (θ d)

open Classical in
/-- The cells of the list `𝒩₁` in the cells of the name `p`, in the copies `Fin n`. -/
noncomputable def subL (θ : 𝒯₁.Z → 𝒯.Z) (𝒩₁ : Finset (ι × 𝒯₁.Z)) (p : Names 𝒯 (ι := ι) 𝒩 n) : Finset (Fin n × 𝒯₁.Z) :=
  ((Finset.univ : Finset (Fin n)) ×ˢ 𝒩₁.image Prod.snd).filter fun x => (p.fac x.1, x.2) ∈ 𝒩₁ ∧ θ x.2 = ids p x.1

theorem mem_subL {θ : 𝒯₁.Z → 𝒯.Z} {𝒩₁ : Finset (ι × 𝒯₁.Z)} {p : Names 𝒯 (ι := ι) 𝒩 n} {x : Fin n × 𝒯₁.Z} : x ∈ subL θ 𝒩₁ p ↔ (p.fac x.1, x.2) ∈ 𝒩₁ ∧ θ x.2 = ids p x.1 := by
  classical
  unfold subL
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨_, h.1, rfl⟩⟩

theorem card_subL (θ : 𝒯₁.Z → 𝒯.Z) (𝒩₁ : Finset (ι × 𝒯₁.Z)) (p : Names 𝒯 (ι := ι) 𝒩 n) : (subL θ 𝒩₁ p).card ≤ n * 𝒩₁.card := by
  classical
  unfold subL
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ Finset.card_image_le

/-- Near the cells of `p` only the inner points of the finer cells in the cells of `p` are near the inner points of the list `𝒩₁`. -/
theorem geo_near {θ : 𝒯₁.Z → 𝒯.Z} (hθ : Refines 𝒯₁ 𝒯 θ) {𝒩₁ : Finset (ι × 𝒯₁.Z)} (p : Names 𝒯 (ι := ι) 𝒩 n) {s d r t : ℝ} (hr : 0 ≤ r) (htd : t < 2 * d / 3) (h : 𝒯.Fits s d)
    (x : Fin n × Plane) (hx : x ∈ nbhd (d / 3) (ownCells p.cell)) (y : Plane) (hy : (p.fac x.1, y) ∈ inn 𝒯₁ 𝒩₁ r) (hxy : dist x.2 y < t) (u : Plane) (hu : dist x.2 u ≤ t) : (x.1, u) ∈ inn 𝒯₁ (subL θ 𝒩₁ p) (r - 2 * t) := by
  obtain ⟨c, hc, hyc⟩ := hy
  obtain ⟨x', hx', hxx'⟩ := hx
  have hcc : θ c = ids p x.1 := by
    by_contra hne
    have h1 := h.apart _ _ hne y (hθ c (hyc y (by rw [dist_self]; exact hr))) x' hx'
    have h2 := dist_triangle y x.2 x'
    rw [dist_comm y x.2] at h2
    linarith
  refine ⟨c, mem_subL.2 ⟨hc, hcc⟩, fun w hw => hyc w ?_⟩
  have h2 := dist_triangle4 y x.2 u w
  rw [dist_comm y x.2] at h2
  simp only at hw ⊢
  linarith

theorem inn_subL {θ : 𝒯₁.Z → 𝒯.Z} (hθ : Refines 𝒯₁ 𝒯 θ) {𝒩₁ : Finset (ι × 𝒯₁.Z)} (p : Names 𝒯 (ι := ι) 𝒩 n) {r : ℝ} (hr : 0 ≤ r) : inn 𝒯₁ (subL θ 𝒩₁ p) r ⊆ ownCells p.cell := by
  rintro x ⟨c, hc, hx⟩
  have h1 := hθ c (hx x.2 (by rw [dist_self]; exact hr))
  have h2 := (mem_subL.1 hc).2
  simp only at h2
  rw [h2] at h1
  exact h1

/-- The inner points of the cells of a name. -/
def innN (p : Names 𝒯 (ι := ι) 𝒩 n) (r : ℝ) : Set (Fin n × Plane) := {x | ∀ y, dist x.2 y ≤ r → y ∈ p.cell x.1}

theorem innN_sub (p : Names 𝒯 (ι := ι) 𝒩 n) {r : ℝ} (hr : 0 ≤ r) : innN p r ⊆ ownCells p.cell := fun x hx => hx x.2 (by rw [dist_self]; exact hr)

theorem inn_id (p : Names 𝒯 (ι := ι) 𝒩 n) (𝒩₁ : Finset (ι × 𝒯.Z)) (r : ℝ) : inn 𝒯 (subL id 𝒩₁ p) r ⊆ innN p r := by
  rintro x ⟨c, hc, hx⟩ y hy
  have h2 := (mem_subL.1 hc).2
  simp only [id] at h2
  have h3 := hx y hy
  rw [h2] at h3
  exact h3

/-- The name `p ∘ s`. -/
noncomputable def pcomp {θ : 𝒯₁.Z → 𝒯.Z} {𝒩₁ : Finset (ι × 𝒯₁.Z)} (p : Names 𝒯 (ι := ι) 𝒩 n) (s : Names 𝒯₁ (subL θ 𝒩₁ p) n') : Names 𝒯₁ (ι := ι) 𝒩₁ n' :=
  ⟨fun i => (p.fac (s.fac i), ids s i), fun i j hij => by
    have hij' : (p.fac (s.fac i), ids s i) = (p.fac (s.fac j), ids s j) := hij
    have h1 : ids s i = ids s j := (Prod.ext_iff.1 hij').2
    have h2 : p.fac (s.fac i) = p.fac (s.fac j) := (Prod.ext_iff.1 hij').1
    have h3 := (mem_subL.1 (s.2.2 i)).2
    have h4 := (mem_subL.1 (s.2.2 j)).2
    have h5 : s.fac i = s.fac j := p.2.1 (Prod.ext h2 (h3.symm.trans ((congrArg θ h1).trans h4)))
    exact s.2.1 (Prod.ext h5 h1), fun i => (mem_subL.1 (s.2.2 i)).1⟩

theorem cells_lift {θ : 𝒯₁.Z → 𝒯.Z} (hθ : Refines 𝒯₁ 𝒯 θ) {𝒩₁ : Finset (ι × 𝒯₁.Z)} (p : Names 𝒯 (ι := ι) 𝒩 n) (s : Names 𝒯₁ (subL θ 𝒩₁ p) n') : ownCells s.cell ⊆ liftReg s.fac (ownCells p.cell) := by
  intro x hx
  have h1 := hθ _ (show x.2 ∈ 𝒯₁.D (ids s x.1) from hx)
  have h2 : θ (ids s x.1) = ids p (s.fac x.1) := (mem_subL.1 (s.2.2 x.1)).2
  rw [h2] at h1
  exact h1

/-- The cells with a margin `ρ`. -/
abbrev shr (𝒯 : Cutting) (ρ : ℝ) : Cutting where
  Z := 𝒯.Z
  D c := {x | ∀ y, dist x y ≤ ρ → y ∈ 𝒯.D c}
  z := 𝒯.z

theorem shr_sub {ρ : ℝ} (hρ : 0 ≤ ρ) (c : 𝒯.Z) : (shr 𝒯 ρ).D c ⊆ 𝒯.D c := fun x hx => hx x (by rw [dist_self]; exact hρ)

theorem shr_fits {s d ρ : ℝ} (hρ : 0 ≤ ρ) (h : 𝒯.Fits s d) : (shr 𝒯 ρ).Fits s d :=
  ⟨fun c => (shr_sub (𝒯 := 𝒯) hρ c).trans (h.small c), fun c c' hc x hx y hy => h.apart c c' hc x (shr_sub (𝒯 := 𝒯) hρ c hx) y (shr_sub (𝒯 := 𝒯) hρ c' hy)⟩

/-- The same name for the cells with a margin. -/
def shrN (ρ : ℝ) (p : Names 𝒯 (ι := ι) 𝒩 n) : Names (shr 𝒯 ρ) (ι := ι) 𝒩 n := ⟨p.1, p.2⟩

theorem shrN_own (ρ : ℝ) (p : Names 𝒯 (ι := ι) 𝒩 n) : ownCells (shrN ρ p).cell = innN p ρ := rfl

theorem Fits.mono {s s' d d' : ℝ} (h : 𝒯.Fits s d) (hs : s ≤ s') (hd : d' ≤ d) : 𝒯.Fits s' d' :=
  ⟨fun c _ hx => (h.small c hx).trans hs, fun c c' hc x hx y hy => hd.trans (h.apart c c' hc x hx y hy)⟩

end

end Steps
end IsingCompleteness
