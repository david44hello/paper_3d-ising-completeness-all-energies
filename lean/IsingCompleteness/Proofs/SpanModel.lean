-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Defs.AllInputs
public import IsingCompleteness.Proofs.SpanDeriv
public import IsingCompleteness.Proofs.SpanSmooth

/-!
# Wave functions of local vectors: weak derivatives from the boosts
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

/-! ### Derivations on local functionals -/

/-- An operation on tests that keeps smoothness and supports. -/
structure GenOp where
  /-- the operation -/
  D : (Vec3 → ℝ) → Vec3 → ℝ
  smooth : ∀ f, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (D f)
  supp : ∀ f, tsupport (D f) ⊆ tsupport f

lemma GenOp.pos (O : GenOp) {f : Vec3 → ℝ} (hf : IsPosTest f) : IsPosTest (O.D f) :=
  ⟨⟨O.smooth f hf.1.1, IsCompact.of_isClosed_subset hf.1.2 (isClosed_tsupport _) (O.supp f)⟩, (O.supp f).trans hf.2⟩

lemma tsupport_of_fderiv {f g : Vec3 → ℝ} (h : ∀ x, fderiv ℝ f x = 0 → g x = 0) : tsupport g ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  by_contra hn
  exact hx (h x (by by_contra h'; exact hn (support_fderiv_subset ℝ (f := f) h')))

/-- The rotation of the plane of `τ` and `x_i`. -/
noncomputable def rotOp (i : Fin 2) : GenOp where
  D := rotationGen i
  smooth := by
    intro f hf
    have h := fun v : Vec3 => (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiff_const (c := v))
    unfold rotationGen
    refine ContDiff.sub (ContDiff.mul ?_ (h _)) (ContDiff.mul ?_ (h _))
    · split_ifs
      · exact contDiff_fst
      · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
  supp := fun f => tsupport_of_fderiv fun x hx => by simp [rotationGen, hx]

/-- The unit vectors of space. -/
def e3 (i : Fin 2) : Vec3 := if i = 0 then (1, 0, 0) else (0, 1, 0)

/-- The derivative in a direction of space. -/
noncomputable def dirOp (i : Fin 2) : GenOp where
  D := fun f x => fderiv ℝ f x (e3 i)
  smooth := fun f hf => (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  supp := fun f => tsupport_of_fderiv fun x hx => by simp [hx]

section vectors
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The vector `A Ω`. -/
noncomputable def vecA (A : OddLocal) : T.H := A.vec T 0

end vectors

/-! ### Kinematics on a mass shell -/

lemma contDiff_ofReal : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff

section kinematics

/-- The component of a momentum. -/
def cp (i : Fin 2) (p : ℝ × ℝ) : ℝ := if i = 0 then p.1 else p.2

end kinematics

/-! ### The shell model -/

section model
variable {S : ScalingSequence} {T : ScalingLimit S} {Mstar : ℝ} (M : ShellModel T Mstar)

/-- The component number `j` of the wave function. -/
noncomputable def Vj (j : Fin M.n) : T.H →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin M.n) →L[ℂ] ℂ).compLpL 2 volume).comp M.V

end model

end IsingCompleteness.Span
