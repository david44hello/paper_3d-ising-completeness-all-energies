-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Defs
public import IsingCompleteness.Limit.Statements

/-!
# The properties of the calculus of clusters

`Calculus Em P` is the list of the properties that the rest of the proof uses. It is constructed in `Calculus/Assembly.lean`. All constants depend on the parameters `P`, on the constants `K` of the symbols and on the rate `c` of the states
only; they do not depend on the scale, on the cells, on the positions of the cells and on the number of the components.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The points of the configuration lie in the regions `B`, for the factors `o`. -/
def InReg {κ : Type} (B : Set (κ × Plane)) {n : ℕ} (o : Fin n → κ) (l : Fin n → Pt) : Prop := ∀ c, (o c, toPlane (l c).2.2) ∈ B

/-- The width of a neighborhood is small compared with the size of a cell. -/
theorem exists_scale_cell (r : ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, r * L + Real.exp (2 * L ^ (1 / 100 : ℝ)) ≤ Real.exp (3 * L ^ (1 / 100 : ℝ)) := by
  have h1 : Tendsto (fun L : ℝ => |r| * ((L ^ (1 / 100 : ℝ)) ^ 100 * Real.exp (-(L ^ (1 / 100 : ℝ))))) atTop (nhds (|r| * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100))).const_mul _
  rw [mul_zero] at h1
  have h2 := (h1.eventually (gt_mem_nhds one_pos)).and (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop 1).and (eventually_ge_atTop (0 : ℝ)))
  obtain ⟨L₀, h3⟩ := eventually_atTop.1 h2
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h3 L hL
  set a : ℝ := L ^ (1 / 100 : ℝ) with ha
  have e1 : a ^ 100 = L := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul a3]
    norm_num
  rw [e1] at a1
  have e2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have b1 : |r| * L ≤ Real.exp a := by
    have h4 := mul_le_mul_of_nonneg_right a1.le (Real.exp_pos a).le
    calc |r| * L = |r| * (L * Real.exp (-a)) * Real.exp a := by rw [mul_assoc, mul_assoc, e2, mul_one]
      _ ≤ _ := by rwa [one_mul] at h4
  have b2 : r * L ≤ |r| * L := mul_le_mul_of_nonneg_right (le_abs_self r) a3
  have b3 : 2 ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have b4 : Real.exp a ≤ Real.exp (2 * a) := Real.exp_le_exp.2 (by linarith)
  have b5 : Real.exp (3 * a) = Real.exp a * Real.exp (2 * a) := by rw [← Real.exp_add]; ring_nf
  rw [b5]
  nlinarith [Real.exp_pos (2 * a)]

/-- The images lie in cells: for every factor `j` of every target component `z` there is one ball of radius `e^{3 L^{1/100}}` that contains all points with the target `j` at which `Ψ` does not vanish and whose sources lie near the regions `B`. If a target
receives contributions from infinitely many far cells, the estimates are false. -/
def Tame (P : CalcParam) (r L : ℝ) {I J : Idx} (B : Reg I) (Ψ : Sym I J) : Prop :=
  ∃ ζ : ∀ z : J.W, J.ι z → Plane, ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (r * L) (B w)) o l → ∀ i, dist (toPlane (l i).2.2) (ζ z (t i)) ≤ Real.exp (3 * L ^ (1 / 100 : ℝ))

/-- The symbol of a function on every component is tame on cells. -/
theorem Tame.diag (P : CalcParam) (r : ℝ) (hr : 0 ≤ r) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ), IsCell L B → Tame P r L B (Sym.diag f) := by
  obtain ⟨L₀, h⟩ := exists_scale_cell r
  refine ⟨L₀, fun L hL I B f hB => ?_⟩
  choose ζ hζ using hB
  refine ⟨ζ, fun w z n o t l _ h0 hin i => ?_⟩
  unfold Sym.diag at h0
  by_cases hw : w = z
  · subst hw
    have ht : t = o := by
      by_contra hne
      exact h0 (by simp [Ne.symm hne])
    subst ht
    obtain ⟨y, hy, hd⟩ := hin i
    have h1 : dist y (ζ w (t i)) ≤ _ := hζ w hy
    exact (dist_triangle _ y _).trans ((add_le_add hd h1).trans (h L hL))
  · exact absurd (by simp [hw]) h0

/-- If all regions lie in one ball about the origin, every symbol is tame. -/
theorem Tame.of_ball (P : CalcParam) (r : ℝ) (hr : 0 ≤ r) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J), (∀ w, B w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))}) → Tame P r L B Ψ := by
  obtain ⟨L₀, h⟩ := exists_scale_cell r
  refine ⟨L₀, fun L hL I J B Ψ hB => ⟨fun _ _ => 0, fun w z n o t l _ _ hin i => ?_⟩⟩
  obtain ⟨y, hy, hd⟩ := hin i
  have h1 : dist y 0 ≤ _ := hB w hy
  exact (dist_triangle _ y _).trans ((add_le_add hd h1).trans (h L hL))

/-- The derivatives of the symbol have bounds without growth in the scale. -/
def Flat (P : CalcParam) (K : ℕ → ℝ) (L A : ℝ) {I J : Idx} (Ψ : Sym I J) : Prop :=
  (∀ N w n o l, Room P.m P.Y (1 / 6) l → ∀ s : Finset J.W, ∑ z ∈ s, ∑ t, symDeriv L N (Ψ w z n o t) l ≤ K N * A) ∧
    ∀ N z n t l, Room P.m P.Y (1 / 6) l → ∀ s : Finset I.W, ∑ w ∈ s, ∑ o, symDeriv L N (Ψ w z n o t) l ≤ K N * A

/-- The group element `U(a) B₁(x₁ / L) B₂(x₂ / L)` in every factor: translations `a i` in space-time and boosts about the origin with small rapidities. -/
noncomputable def ScalingLimit.smallMotion (T : ScalingLimit S) {ι : Type} [Fintype ι] (L : ℝ) (a : ι → Vec3 × (ℝ × ℝ)) : T.HH ι →L[ℂ] T.HH ι :=
  HT.map fun i => (T.U (a i).1).comp ((T.boost 0 ((a i).2.1 / L)).comp (T.boost 1 ((a i).2.2 / L)))

/-- `e^{i (K_j / L - P_j)}` in every factor, written as `e^{-iLH} e^{iK_j/L} e^{iLH}`. -/
noncomputable def ScalingLimit.boostStep (T : ScalingLimit S) (I : Idx) (j : Fin 2) (L τ : ℝ) : T.Fam I →L[ℂ] T.Fam I :=
  (T.evolF I L).comp ((famMap T fun _ => HT.map fun _ => T.boost j (τ / L)).comp (T.evolF I (-L)))

/-- The energy, the momentum and the first moment `E x` of the points in every factor. -/
noncomputable def totals {κ : Type} [DecidableEq κ] {n : ℕ} (o : Fin n → κ) (l : Fin n → Pt) (i : κ) : ℝ × Graf.V2 × Graf.V2 :=
  (∑ c with o c = i, (l c).1, ∑ c with o c = i, (l c).2.1, ∑ c with o c = i, (l c).1 • (l c).2.2)

/-- **The calculus of clusters.** -/
structure Calculus (P : CalcParam) where
  /-- the operator of a symbol at the scale `L`, for vectors in the regions `B` -/
  op : ∀ {I J : Idx} (_L : ℝ) (_B : Reg I) (_Ψ : Sym I J), T.Fam I →L[ℂ] T.Fam J
  /-- the reach of the operators in units of the scale -/
  r₀ : ℝ
  r₀_pos : 0 < r₀
  r₀_small : r₀ ≤ P.ε₀
  add : ∀ K : ℕ → ℝ, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B : Reg I) (Ψ Φ : Sym I J) (A A' : ℝ), IsSym P K L A Ψ → IsSym P K L A' Φ → IsCell L B → Tame P r₀ L B Ψ → Tame P r₀ L B Φ → op L B (fun w z n o t l => Ψ w z n o t l + Φ w z n o t l) = op L B Ψ + op L B Φ
  smul : ∀ K : ℕ → ℝ, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B : Reg I) (a : ℂ) (Ψ : Sym I J) (A : ℝ), IsSym P K L A Ψ → IsCell L B → Tame P r₀ L B Ψ → op L B (fun w z n o t l => a * Ψ w z n o t l) = a • op L B Ψ
  /-- The operator acts between single components as the operator of the symbol between them. -/
  component : ∀ K : ℕ → ℝ, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B : Reg I) (Ψ : Sym I J) (A : ℝ) (w : I.W) (z : J.W) (x : T.HH (I.ι w)), IsSym P K L A Ψ → IsCell L B → Tame P r₀ L B Ψ →
    op L B Ψ (T.famSingle I w x) z = op L (I := Idx.single (I.ι w)) (J := Idx.single (J.ι z)) (fun _ => B w) (Ψ.component w z) (T.famSingle (Idx.single (I.ι w)) () x) ()
  /-- Small times keep states localized. -/
  motion : ∀ c > 0, ∃ c' > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q τ : ℝ), IsCell L B → Y' ≤ P.Y → |τ| ≤ 1 → IsState Em c L Y' q B v →
    IsState Em c' L Y' q (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (T.evolF I τ v)
  /-- **Localization.** The values of a symbol in the regions `B'` give a state on a neighborhood of `B'`. -/
  localize : ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ c' > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (B' : Reg J) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsCell L B → IsCell L B' → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (r₀ * L) (B w)) o l → InReg (B' z) t l) →
      ∃ u : T.Fam J, IsState Em c' L ((1 + 1 / Real.log L) * Y') (C * A * q) (Reg.nbhd (r₀ * L) B') u ∧ ‖op L B Ψ v - u‖ ≤ C * A * q * L ^ (-(N : ℝ))
  /-- Only the values of the symbol near the state matter, up to exponentially small errors. -/
  far : ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ c' > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsCell L B → Tame P r₀ L B Ψ → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → InReg (nbhd (r₀ * L) (B w)) o l → Ψ w z n o t l = 0) → ‖op L B Ψ v‖ ≤ C * A * q * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))
  /-- The operator does not depend on the regions. -/
  region : ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B B' : Reg I) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsCell L B → IsCell L B' → Tame P r₀ L B Ψ → Tame P r₀ L B' Ψ → Y' ≤ P.Y → IsState Em c L Y' q B v → IsState Em c L Y' q B' v → ‖op L B Ψ v - op L B' Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ))
  /-- **Products.** `B'` contains the image of the first operator. -/
  comp : ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J J' : Idx) (Ψ : Sym I J) (Φ : Sym J J') (A A' : ℝ) (B : Reg I) (B' : Reg J) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsSym P K L A' Φ → IsCell L B → IsCell L B' → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (r₀ * L) (B w)) o l → ∀ i, nbhd (r₀ * L) {(t i, toPlane (l i).2.2)} ⊆ B' z) → Tame P r₀ L B' Φ →
      ‖op L B' Φ (op L B Ψ v) - op L B (Φ.comp Ψ) v‖ ≤ C * A * A' * q * L ^ (-(1 / 2) : ℝ)
  /-- Products of symbols with disjoint supports are negligible. -/
  comp_disjoint : ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J J' : Idx) (Ψ : Sym I J) (Φ : Sym J J') (A A' : ℝ) (B : Reg I) (B' : Reg J) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsSym P K L A' Φ → IsCell L B → IsCell L B' → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (r₀ * L) (B w)) o l → ∀ i, nbhd (r₀ * L) {(t i, toPlane (l i).2.2)} ⊆ B' z) →
      Tame P r₀ L B' Φ → Sym.Disjoint P Φ Ψ → ‖op L B' Φ (op L B Ψ v)‖ ≤ C * A * A' * q * L ^ (-(N : ℝ))
  /-- **Adjoints**, tested with an arbitrary family `b`. -/
  adj : ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (B' : Reg J) (v : T.Fam I) (b : T.Fam J) (Y' q : ℝ),
    IsSym P K L A Ψ → IsCell L B → IsCell L B' → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (r₀ * L) (B w)) o l → ∀ i, nbhd (r₀ * L) {(t i, toPlane (l i).2.2)} ⊆ B' z) → Tame P r₀ L B' Ψ.adj →
      ‖⟪b, op L B Ψ v⟫_ℂ - ⟪op L B' Ψ.adj b, v⟫_ℂ‖ ≤ C * A * q * ‖b‖ * L ^ (-(1 / 2) : ℝ)
  /-- **Norms**, on all vectors. -/
  norm_le : ∀ (K : ℕ → ℝ), ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A s : ℝ) (B : Reg I), IsSym P K L A Ψ → IsCell L B → Tame P r₀ L B Ψ → Ψ.SupLE P s →
    ‖op L B Ψ‖ ≤ s + C * A * L ^ (-(P.δ / 4))
  /-- **Positivity.** -/
  nonneg : ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (Ψ : Sym I I) (A : ℝ) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsCell L B → Tame P r₀ L B Ψ → Y' ≤ P.Y → IsState Em c L Y' q B v → Ψ.Nonneg P → -(C * A * q ^ 2 * L ^ (-(P.δ / 2))) ≤ (⟪v, op L B Ψ v⟫_ℂ).re
  /-- **The evolution in time** moves the points with their velocities. -/
  flow : ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A τ : ℝ) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsSym P K L A (Ψ.flow τ) → |τ| ≤ 1 → IsCell L B → Tame P r₀ L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ → Tame P r₀ L B (Ψ.flow τ) → Y' ≤ P.Y → IsState Em c L Y' q B v →
      ‖op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ (T.evolF I τ v) - T.evolF J τ (op L B (Ψ.flow τ) v)‖ ≤ C * A * q * L ^ (-(3 / 2) : ℝ)
  /-- **The identity.** -/
  unit : ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → Y' ≤ P.Y → IsState Em c L Y' q B v →
    ‖op L B (Sym.diag fun _ _ _ _ => 1) v - v‖ ≤ C * q * L ^ (-(N : ℝ))
  /-- **Functions of the total energies and momenta** of the factors: the symbol is `∫ h(a) e^{i ∑ (E_i a_i⁰ - P_i · 𝐚_i)} da`. -/
  totals : ∀ (k : ℕ) (h : 𝓢(Fin k → Vec3, ℂ)), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (e : ∀ w, I.ι w ≃ Fin k) (D : T.Fam I →L[ℂ] T.Fam I) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    (∀ u w, D u w = ∫ a : Fin k → Vec3, h a • (HT.map fun i => T.U (a (e w i))) (u w)) → IsCell L B → Y' ≤ P.Y → IsState Em c L Y' q B v →
      ‖op L B (Sym.diag fun w _ o l => ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 -
          (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) v - D v‖ ≤ C * q * L ^ (-(N : ℝ))
  /-- **Change of the scale.** The symbol is tame at all scales between the two. -/
  scale : ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (L' : ℝ) (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), L ≤ L' → L' ≤ Real.exp (L ^ (1 / 40 : ℝ)) →
    IsSym P K L A Ψ → IsSym P K L' A Ψ → IsCell L B → (∀ M, L ≤ M → M ≤ L' → Tame P r₀ M B Ψ) → Y' ≤ P.Y → IsState Em c L Y' q B v → ‖op L' B Ψ v - op L B Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ))
  /-- **Product maps.** If the symbol only renames the factors by `β` near the state, the operator is the product map of the pieces. -/
  relabel : ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (β : ι → κ) (Ψ : Sym (Idx.single ι) (Idx.single κ)) (A : ℝ) (B : Set (ι × Plane))
    (v : T.Fam (Idx.single ι)) (Y' q : ℝ), IsSym P K L A Ψ → IsCell (I := Idx.single ι) L (fun _ => B) → Y' ≤ P.Y → IsState Em c L Y' q (I := Idx.single ι) (fun _ => B) v → SeparatedBy β ((P.ε₂ + 3 * r₀) * L) B →
    Fintype.card ι * P.m ≤ 2 * P.Y → Function.Surjective β → (∀ n (o : Fin n → ι) (t : Fin n → κ) l, Room P.m P.Y (1 / 6) l → InReg (nbhd (r₀ * L) B) o l → Ψ () () n o t l = if t = β ∘ o ∧ Function.Surjective o then 1 else 0) →
      ‖Em.emb κ (op L (fun _ => B) Ψ v ()) - S.Kread ω β (nbhd (r₀ * L) B) (Em.emb ι (v ()))‖ ≤ C * (A + 1) * q * L ^ (-(N : ℝ))
  /-- **One cluster in every factor.** For a state on small balls only the configurations with one point in every factor matter, and there the operator is the integral of small motions. -/
  one_point : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (h : 𝓢(ι → Vec3 × (ℝ × ℝ), ℂ)) (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (f : ∀ n : ℕ, (Fin n → ι) → (Fin n → Pt) → ℂ) (z : ι → Plane)
    (v : T.Fam (Idx.single ι)) (Y' q : ℝ), IsSym P K L 1 (Sym.diag (I := Idx.single ι) fun _ => f) → (∀ i, dist (z i) 0 ≤ L ^ (1 + P.δ)) → Y' ≤ P.Y →
    IsState Em c L Y' q (I := Idx.single ι) (fun _ => balls z fun _ => L ^ (1 / 2 : ℝ)) v →
    (∀ (o : Fin (Fintype.card ι) ≃ ι) l, Room P.m P.Y (1 / 6) l → f _ o l = ∫ a, h a * Complex.exp (Complex.I * ((∑ i, ((l (o.symm i)).1 * (a i).1.2.2 - (l (o.symm i)).2.1 0 * (a i).1.1 - (l (o.symm i)).2.1 1 * (a i).1.2.1 +
      (l (o.symm i)).1 * ((l (o.symm i)).2.2 0 * (a i).2.1 + (l (o.symm i)).2.2 1 * (a i).2.2) / L) : ℝ) : ℂ))) →
      (let u : T.HH ι := op L (fun _ => balls z fun _ => L ^ (1 / 2 : ℝ)) (Sym.diag (I := Idx.single ι) fun _ => f) v ()
        let x : T.HH ι := v ()
        ‖u - ∫ a, h a • T.smallMotion L a x‖) ≤ C * q * L ^ (-(1 / 2) : ℝ)
  /-- **Commutators with small boosts.** `ξ` is one near the support of the gradient of `Ψ`. -/
  boost_comm : ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (Ψ : Sym I I) (ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) (B : Reg I) (v : T.Fam I) (Y' q τ : ℝ) (j : Fin 2), IsSym P K L 1 Ψ → Flat P K L 1 Ψ → IsSym P K L 1 (Sym.diag ξ) → Flat P K L 1 (Sym.diag ξ) → |τ| ≤ 1 →
    (∀ w, B w ⊆ {x | dist x.2 0 ≤ 2 * L ^ (1 + P.δ)}) → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K 0 * L) →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, Ψ w z n o t l' = Ψ w z n o t l) ∨ ∀ᶠ l' in nhds l, ξ w n o l' = 1) →
      ‖op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ (T.boostStep I j L τ v) - T.boostStep I j L τ (op L B Ψ v)‖ ≤ C / L * ‖op L B (Sym.diag ξ) v‖ + C * q * L ^ (-(3 / 2) : ℝ)

/-- The calculi for different parameters agree on the symbols that belong to both. -/
def Compatible (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) : Prop :=
  ∀ (P P' : CalcParam) (h : P.m = T.m) (h' : P'.m = T.m) (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsSym P' K L A Ψ → IsCell L B → Tame P P.ε₀ L B Ψ → Tame P' P'.ε₀ L B Ψ → Y' ≤ P.Y → Y' ≤ P'.Y → IsState Em c L Y' q B v → ‖(𝒦 P h).op L B Ψ v - (𝒦 P' h').op L B Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ))

end

end IsingCompleteness
