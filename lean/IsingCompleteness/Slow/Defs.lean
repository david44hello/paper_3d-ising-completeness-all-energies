-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Interface

/-!
# Splitting maps, towers of scales, and slow vectors
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Weights of the clusters of a configuration -/

/-- What is fixed once for the splitting maps: the noise, its strength `σ`, and a smooth function `ϖ` of the plane with support in the ball of radius two and `∑_z ϖ(x - z)² = 1` over the integer points. -/
structure Cut where
  θ : Graf.Noise
  σ : ℝ
  ϖ : Graf.V2 → ℝ
  σ_pos : 0 < σ
  smooth : ContDiff ℝ (⊤ : ℕ∞) ϖ
  support : ∀ x, 2 ≤ ‖x‖ → ϖ x = 0
  sum_sq : ∀ x, ∑' z : ℤ × ℤ, ϖ (x - !₂[(z.1 : ℝ), (z.2 : ℝ)]) ^ 2 = 1

/-- The partition into the sets on which `f` is constant. -/
noncomputable def kerPart {ι κ : Type} [Fintype ι] [DecidableEq ι] (f : ι → κ) : Graf.Part ι := by
  classical exact Finpartition.ofSetoid (Setoid.ker f)

section
variable (Z : Cut) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The weight `p_a` of the partition `a` at the resolution `r`. -/
noncomputable def Cut.wt (r : ℝ) (l : ι → Pt) (a : Graf.Part ι) : ℝ := Graf.weight Z.θ r Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) a

/-- The amplitude `j_a = p_a (∑_b p_b²)^{-1/2}`. -/
noncomputable def Cut.amp (r : ℝ) (l : ι → Pt) (a : Graf.Part ι) : ℝ := Z.wt r l a / Real.sqrt (∑ b, Z.wt r l b ^ 2)

/-- The weight of the partition with one cluster. -/
noncomputable def Cut.one (r : ℝ) (l : ι → Pt) : ℝ := Z.wt r l (kerPart fun _ => ())

/-- `η_r = 1 - p_one`: one if some points are far from each other at the resolution `r`, and zero if all are close. -/
noncomputable def Cut.spread (r : ℝ) (l : ι → Pt) : ℝ := 1 - Z.one r l

/-- The centre of energy of all points. -/
noncomputable def centre (l : ι → Pt) : Graf.V2 := (∑ c, (l c).1)⁻¹ • ∑ c, (l c).1 • (l c).2.2

/-- The velocity `p / E` of the sum of the points of `C`. -/
noncomputable def velC (l : ι → Pt) (C : Finset ι) : Graf.V2 := (∑ c ∈ C, (l c).1)⁻¹ • ∑ c ∈ C, (l c).2.1

/-- `q_r = ∑_a p_a ∑_{C ∈ a} E_C |v_C - v̄|²`: the kinetic energy of the clusters relative to each other. -/
noncomputable def Cut.kin (r : ℝ) (l : ι → Pt) : ℝ :=
  ∑ a : Graf.Part ι, Z.wt r l a * ∑ C ∈ a.parts, (∑ c ∈ C, (l c).1) * ‖velC l C - velC l Finset.univ‖ ^ 2

end

/-! ### The splitting map -/

/-- The family that arises if every factor `i` of the component `w` is cut into `κ i` numbered clusters with positions in the lattice of the integer points. -/
def Idx.split (I : Idx) : Idx :=
  ⟨Σ w : I.W, Σ κ : I.ι w → ℕ, ((Σ i, Fin (κ i)) → ℤ × ℤ), fun x => Σ i : I.ι x.1, Fin (x.2.1 i)⟩

/-- The symbol of the splitting map at the resolution `L`: in every factor the amplitude `j_a` of the partition given by the new labels, `(k!)^{-1/2}` for the numbering, and the functions `ϖ` of the centres of the new clusters. -/
noncomputable def Cut.splitSym (Z : Cut) (L : ℝ) (I : Idx) : Sym I I.split := by
  classical exact fun w x n o t l =>
    if h : w = x.1 then
      if (∀ c, (t c).1 = h ▸ o c) ∧ Function.Surjective t ∧ Function.Surjective o then
        ((∏ i : I.ι x.1, (Real.sqrt (x.2.1 i).factorial)⁻¹ * Z.amp L (fun c : {c // (t c).1 = i} => l c.1) (kerPart fun c : {c // (t c).1 = i} => t c.1)) *
          ∏ f : (Σ i : I.ι x.1, Fin (x.2.1 i)), Z.ϖ (L⁻¹ • centre (fun c : {c // t c = f} => l c.1) - !₂[((x.2.2 f).1 : ℝ), ((x.2.2 f).2 : ℝ)]) : ℝ)
      else 0
    else 0

/-- The balls of radius `C L` about the positions of the new factors. -/
def splitReg (C L : ℝ) (I : Idx) : Reg I.split := fun x => {y | dist y.2 (L * (x.2.2 y.1).1, L * (x.2.2 y.1).2) ≤ C * L}

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P) (Z : Cut)

/-- The result of a tower: the family of the last step, the regions of its factors and the composed map. -/
structure Tower (T : ScalingLimit S) (I : Idx) where
  J : Idx
  reg : Reg J
  map : T.Fam I →L[ℂ] T.Fam J

/-- `V = S_{ρ_n} ⋯ S_{ρ_1}` for the list `[ρ_1, …, ρ_n]`, beginning with the regions `B`. `C₃` is the constant of the regions of the splitting maps. -/
noncomputable def Calculus.tower (C₃ : ℝ) : List ℝ → ∀ I : Idx, Reg I → Tower T I
  | [], I, B => ⟨I, B, ContinuousLinearMap.id ℂ _⟩
  | ρ :: rest, I, B =>
    let r := Calculus.tower C₃ rest I.split (splitReg C₃ ρ I)
    ⟨r.J, r.reg, r.map.comp (𝒞.op ρ B (Z.splitSym ρ I))⟩

/-- The value of the symbol `f`, which does not see the factors, at the scale `L` on the image of the tower: `⟨V v, Op_L(f) V v⟩`. -/
noncomputable def Calculus.value (C₃ : ℝ) (ρs : List ℝ) (L : ℝ) (f : ∀ n, (Fin n → Pt) → ℂ) (I : Idx) (B : Reg I) (v : T.Fam I) : ℂ :=
  let r := 𝒞.tower Z C₃ ρs I B
  ⟪r.map v, 𝒞.op L r.reg (Sym.diag fun _ n _ l => f n l) (r.map v)⟫_ℂ

/-- The smallest `2^k L` with `e^{(2^k L)^{1/100}} ≥ X`. -/
noncomputable def nextScale (L X : ℝ) : ℝ := 2 ^ sInf {k : ℕ | X ≤ Real.exp ((2 ^ k * L) ^ (1 / 100 : ℝ))} * L

/-- The tower of scales that begins with the resolution `L` for states on a ball of radius `X`: `ρ_i = λ_i³`, with `λ_1` the next scale for `X` and `λ_{i+1}` the next scale for `C₃ ρ_i`, as long as `λ_i > L`. -/
noncomputable def scales (C₃ L : ℝ) : ℕ → ℝ → List ℝ
  | 0, _ => []
  | n + 1, X => if nextScale L X ≤ L then [] else nextScale L X ^ 3 :: scales C₃ L n (C₃ * nextScale L X ^ 3)

/-- The tower for the time `t`: states on the ball of radius `4 t^{1 + δ}`. -/
noncomputable def scalesAt (P : CalcParam) (C₃ L t : ℝ) : List ℝ := scales C₃ L (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ))

/-! ### Localized vectors and slow vectors -/

/-- A vector of `ℋ` as a family with one component and one factor. -/
noncomputable def ScalingLimit.toFam (T : ScalingLimit S) : T.H →ₗᵢ[ℂ] T.Fam Idx.one :=
  (T.famSingle Idx.one ()).comp (HT.unique (ι := Unit) (E := fun _ => T.H)).symm.toLinearIsometry

/-- The ball of radius `r` about the origin as a region. -/
def ballReg (r : ℝ) : Reg Idx.one := fun _ => {x | dist x.2 0 ≤ r}

end

end IsingCompleteness
