-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.HaagRuelle.Schwartz

/-!
# Products of groups of fields

A block is a group of fields with one joint test function. A list of blocks gives the vector `vecL T L`: the
product of the groups, applied to the vacuum. The points are numbered by natural numbers here, `evalL L x` is
the value of the product of all tests at a sequence `x` of points.
-/

@[expose] public section

namespace IsingCompleteness.HR
open scoped BigOperators InnerProductSpace SchwartzMap
open Filter Topology

/-! ### Sequences of points -/

/-- Sequences of points. -/
abbrev Sq := ℕ → Vec3

/-- The first `n` points. -/
def ini (n : ℕ) (x : Sq) : Fin n → Vec3 := fun i => x i

lemma ini_surj (n : ℕ) (y : Fin n → Vec3) : ∃ x : Sq, ini n x = y := by
  refine ⟨fun j => if h : j < n then y ⟨j, h⟩ else 0, ?_⟩
  funext i
  simp [ini]

lemma sch_ext {n : ℕ} {f g : 𝓢(Fin n → Vec3, ℂ)} (h : ∀ x : Sq, f (ini n x) = g (ini n x)) : f = g := by
  ext y
  obtain ⟨x, rfl⟩ := ini_surj n y
  exact h x

lemma tensorS_ini {n k : ℕ} (f : 𝓢(Fin n → Vec3, ℂ)) (g : 𝓢(Fin k → Vec3, ℂ)) (x : Sq) :
    tensorS f g (ini (n + k) x) = f (ini n x) * g (ini k fun i => x (n + i)) := rfl

/-! ### Blocks and lists of blocks -/

/-- A group of fields with a joint test. -/
structure Blk where
  /-- the number of fields -/
  n : ℕ
  /-- the test -/
  g : 𝓢(Fin n → Vec3, ℂ)

/-- The constant `1` for no points. -/
noncomputable def oneS : 𝓢(Fin 0 → Vec3, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun _ => (1 : ℂ)) (HasCompactSupport.of_compactSpace _)
    contDiff_const

lemma oneS_apply (x : Fin 0 → Vec3) : oneS x = 1 := rfl

/-- The number of all fields. -/
def tot : List Blk → ℕ
  | [] => 0
  | b :: L => b.n + tot L

/-- The product of all tests. -/
noncomputable def tens : ∀ L : List Blk, 𝓢(Fin (tot L) → Vec3, ℂ)
  | [] => oneS
  | b :: L => tensorS b.g (tens L)

/-- The product of all tests on a sequence of points. -/
noncomputable def evalL : List Blk → Sq → ℂ
  | [], _ => 1
  | b :: L, x => b.g (ini b.n x) * evalL L fun i => x (b.n + i)

lemma tens_ini : ∀ (L : List Blk) (x : Sq), tens L (ini (tot L) x) = evalL L x
  | [], _ => rfl
  | b :: L, x => by
    change tensorS b.g (tens L) (ini (b.n + tot L) x) = _
    rw [tensorS_ini, tens_ini L]
    rfl

section Vectors

variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The product of the groups of fields, applied to the vacuum. -/
noncomputable def vecL (L : List Blk) : T.H := T.field (tot L) (tens L)

lemma vecL_eq {n : ℕ} (f : 𝓢(Fin n → Vec3, ℂ)) (L : List Blk) (hn : tot L = n)
    (h : ∀ x : Sq, f (ini n x) = evalL L x) : vecL T L = T.field n f := by
  subst hn
  rw [vecL, sch_ext (f := tens L) (g := f) fun x => by rw [tens_ini, h]]

lemma vecL_nil : vecL T [] = T.vac := by
  change T.field 0 oneS = _
  rw [T.field_zero, oneS_apply, one_smul]

end Vectors

end IsingCompleteness.HR
