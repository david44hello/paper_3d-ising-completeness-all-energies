-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.PinsBulk

/-!
# Mixing with pinned spins on the cylinder over the periodic row
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory Filter

namespace PinsAux

/-! ### Windows as chains of rows -/

section Chain
variable {X : Type*} [Fintype X]

/-- The weight of a chain of `K + 1` states with the step `T` and the vector `v` at both ends. -/
noncomputable def chainW (v : X → ℝ) (T : X → X → ℝ) (K : ℕ) (s : Fin (K + 1) → X) : ℝ :=
  v (s 0) * (∏ i : Fin K, T (s i.castSucc) (s i.succ)) * v (s (Fin.last K))

theorem chain_top (v : X → ℝ) (T : X → X → ℝ) (hT : ∀ x, ∑ y, T x y * v y = v x) (K : ℕ)
    (F : (Fin (K + 1) → X) → ℝ) :
    ∑ s : Fin (K + 2) → X, F (fun i => s i.castSucc) * chainW v T (K + 1) s = ∑ s, F s * chainW v T K s := by
  rw [← (Fin.snocEquiv (fun _ : Fin (K + 2) => X)).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ x : X, F (fun i => (Fin.snocEquiv (fun _ : Fin (K + 2) => X)) (x, s) i.castSucc) *
      chainW v T (K + 1) ((Fin.snocEquiv (fun _ : Fin (K + 2) => X)) (x, s)) =
      F s * (v (s 0) * ∏ i : Fin K, T (s i.castSucc) (s i.succ)) * (T (s (Fin.last K)) x * v x) := by
    intro x
    have h1 : ∀ i : Fin (K + 1), (Fin.snocEquiv (fun _ : Fin (K + 2) => X)) (x, s) i.castSucc = s i :=
      fun i => Fin.snoc_castSucc (α := fun _ => X) x s i
    have h2 : (Fin.snocEquiv (fun _ : Fin (K + 2) => X)) (x, s) (Fin.last (K + 1)) = x :=
      Fin.snoc_last (α := fun _ => X) x s
    generalize (Fin.snocEquiv (fun _ : Fin (K + 2) => X)) (x, s) = g at h1 h2
    unfold chainW
    rw [Fin.prod_univ_castSucc, h2, Fin.succ_last, h2, ← Fin.castSucc_zero]
    simp only [Fin.succ_castSucc, h1]
    ring
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum, hT]
  unfold chainW
  ring

theorem chain_bottom (v : X → ℝ) (T : X → X → ℝ) (hT : ∀ y, ∑ x, v x * T x y = v y) (K : ℕ)
    (F : (Fin (K + 1) → X) → ℝ) :
    ∑ s : Fin (K + 2) → X, F (fun i => s i.succ) * chainW v T (K + 1) s = ∑ s, F s * chainW v T K s := by
  rw [← (Fin.consEquiv (fun _ : Fin (K + 2) => X)).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ x : X, F (fun i => (Fin.consEquiv (fun _ : Fin (K + 2) => X)) (x, s) i.succ) *
      chainW v T (K + 1) ((Fin.consEquiv (fun _ : Fin (K + 2) => X)) (x, s)) =
      F s * ((∏ i : Fin K, T (s i.castSucc) (s i.succ)) * v (s (Fin.last K))) * (v x * T x (s 0)) := by
    intro x
    have h1 : ∀ i : Fin (K + 1), (Fin.consEquiv (fun _ : Fin (K + 2) => X)) (x, s) i.succ = s i :=
      fun i => Fin.cons_succ (α := fun _ => X) x s i
    have h2 : (Fin.consEquiv (fun _ : Fin (K + 2) => X)) (x, s) 0 = x :=
      Fin.cons_zero (α := fun _ => X) x s
    generalize (Fin.consEquiv (fun _ : Fin (K + 2) => X)) (x, s) = g at h1 h2
    unfold chainW
    rw [Fin.prod_univ_succ, h2, Fin.castSucc_zero, h2, ← Fin.succ_last]
    simp only [← Fin.succ_castSucc, h1]
    ring
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum, hT]
  unfold chainW
  ring

end Chain

section Window
variable {n : ℕ} {β : ℝ} (P : Perron n β)

theorem power_one_apply (σ τ : Row (Square n)) : P.power 1 σ τ = P.lam⁻¹ * transfer n β σ τ := by
  unfold Perron.power
  rw [pow_one]
  rfl

theorem transfer_symm (σ τ : Row (Square n)) : transfer n β σ τ = transfer n β τ σ := by
  unfold transfer
  simp only [Matrix.of_apply, mul_comm (spin (σ _))]
  congr 1
  ring

theorem power_vec (σ : Row (Square n)) : ∑ τ, P.power 1 σ τ * P.vec τ = P.vec σ := by
  have h := congrFun P.eig σ
  have h1 : ∑ τ, transfer n β σ τ * P.vec τ = P.lam * P.vec σ := h
  simp only [power_one_apply, mul_assoc]
  rw [← Finset.mul_sum, h1, inv_mul_cancel_left₀ P.lam_pos.ne']

theorem vec_power (τ : Row (Square n)) : ∑ σ, P.vec σ * P.power 1 σ τ = P.vec τ := by
  rw [← power_vec P τ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [power_one_apply, power_one_apply, transfer_symm σ τ]
  ring

theorem window_step (K : ℕ) (F : Row (Window K n) → ℝ) :
    ∑ σ : Row (Window (K + 2) n), F (fun x => σ (⟨x.1.1 + 1, by omega⟩, x.2)) * P.window (K + 2) σ =
      ∑ σ, F σ * P.window K σ := by
  rw [← (Equiv.curry (Fin (K + 2 + 1)) (Square n) Bool).symm.sum_comp,
    ← (Equiv.curry (Fin (K + 1)) (Square n) Bool).symm.sum_comp]
  have h1 := chain_top P.vec (P.power 1) (power_vec P) (K + 1)
    (fun s => F ((Equiv.curry (Fin (K + 1)) (Square n) Bool).symm fun i => s i.succ))
  have h2 := chain_bottom P.vec (P.power 1) (vec_power P) K
    (fun s => F ((Equiv.curry (Fin (K + 1)) (Square n) Bool).symm s))
  exact h1.trans h2

theorem window_restrict (J M : ℕ) (F : Row (Window J n) → ℝ) :
    ∑ σ : Row (Window (J + 2 * M) n), F (fun x => σ (⟨x.1.1 + M, by omega⟩, x.2)) *
      P.window (J + 2 * M) σ = ∑ σ, F σ * P.window J σ := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [← ih]
    exact window_step P (J + 2 * M) (fun σ => F (fun x => σ (⟨x.1.1 + M, by omega⟩, x.2)))

theorem window_pos (J : ℕ) (σ : Row (Window J n)) : 0 < P.window J σ := by
  unfold Perron.window
  refine mul_pos (mul_pos (P.vec_pos _) (Finset.prod_pos fun i _ => ?_)) (P.vec_pos _)
  rw [power_one_apply]
  exact mul_pos (inv_pos.2 P.lam_pos) (Real.exp_pos _)

end Window

/-! ### Arithmetic on the cycle -/

section Cycle
variable {n : ℕ}

/-- The point at the signed distance `z` from `a` on the cycle. -/
def cyc (a : Fin n) (z : ℤ) : Fin n := ⟨(((a.1 : ℤ) + z) % n).toNat, by
  have h0 : (0 : ℤ) < n := by have := a.pos; omega
  have h1 := Int.emod_nonneg ((a.1 : ℤ) + z) h0.ne'
  have h2 := Int.emod_lt_of_pos ((a.1 : ℤ) + z) h0
  omega⟩

theorem cyc_spec (a : Fin n) (z : ℤ) : ∃ q : ℤ, (a.1 : ℤ) + z = (cyc a z).1 + n * q := by
  have h0 : (0 : ℤ) < n := by have := a.pos; omega
  refine ⟨((a.1 : ℤ) + z) / n, ?_⟩
  have h3 : (((cyc a z).1 : ℕ) : ℤ) = ((a.1 : ℤ) + z) % n :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
  rw [h3]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem cyc_eq (a c : Fin n) (z q : ℤ) (h : (a.1 : ℤ) + z = c.1 + n * q) : cyc a z = c := by
  obtain ⟨q', hq'⟩ := cyc_spec a z
  have h1 := (cyc a z).isLt
  have h2 := c.isLt
  have h3 : ((cyc a z).1 : ℤ) - c.1 = 0 :=
    Int.eq_zero_of_abs_lt_dvd (m := n) ⟨q - q', by rw [mul_sub]; linarith⟩
      (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem cyc_inj (a : Fin n) {z z' : ℤ} (h : cyc a z = cyc a z') (hz : |z - z'| < n) : z = z' := by
  obtain ⟨q, hq⟩ := cyc_spec a z
  obtain ⟨q', hq'⟩ := cyc_spec a z'
  rw [h] at hq
  have h3 : z - z' = 0 :=
    Int.eq_zero_of_abs_lt_dvd (m := n) ⟨q - q', by rw [mul_sub]; linarith⟩ hz
  omega

theorem cyc_diff {a b c : Fin n} {z z' : ℤ} (h : cyc c z = b) (h' : cyc c z' = a) :
    cyc a (z - z') = b := by
  obtain ⟨q, hq⟩ := cyc_spec c z
  obtain ⟨q', hq'⟩ := cyc_spec c z'
  rw [h] at hq
  rw [h'] at hq'
  exact cyc_eq a b _ (q - q') (by rw [mul_sub]; linarith)

theorem nextOn_spec (c : Fin n) :
    (nextOn c).1 = c.1 + 1 ∨ ((nextOn c).1 = 0 ∧ c.1 + 1 = n) := by
  have hc := c.isLt
  change (c.1 + 1) % n = c.1 + 1 ∨ ((c.1 + 1) % n = 0 ∧ c.1 + 1 = n)
  rcases Nat.lt_or_ge (c.1 + 1) n with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have h1 : c.1 + 1 = n := by omega
    exact Or.inr ⟨by rw [h1, Nat.mod_self], h1⟩

theorem nextOn_injective : Function.Injective (nextOn (n := n)) := by
  intro a b h
  have h1 := nextOn_spec a
  have h2 := nextOn_spec b
  rw [h] at h1
  exact Fin.ext (by omega)

theorem nextOn_cyc (a : Fin n) (z : ℤ) : nextOn (cyc a z) = cyc a (z + 1) := by
  obtain ⟨q, hq⟩ := cyc_spec a z
  rcases nextOn_spec (cyc a z) with h | ⟨h, h'⟩
  · exact (cyc_eq a _ _ q (by rw [h]; push_cast; linarith)).symm
  · refine (cyc_eq a _ _ (q + 1) ?_).symm
    have h2 : (((cyc a z).1 : ℕ) : ℤ) + 1 = n := by exact_mod_cast h'
    rw [h, mul_add]
    push_cast
    linarith

theorem cycleDist_cyc (a : Fin n) (z : ℤ) (r : ℕ) (h1 : -(r : ℤ) ≤ z) (h2 : z ≤ r) (hn : 2 * r + 1 ≤ n) :
    cycleDist a (cyc a z) ≤ r := by
  obtain ⟨q, hq⟩ := cyc_spec a z
  have h3 := (cyc a z).isLt
  have h4 := a.isLt
  have hq1 : q ≤ 1 := by
    by_contra hh
    have : (n : ℤ) * 2 ≤ n * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hq2 : -1 ≤ q := by
    by_contra hh
    have : (n : ℤ) * q ≤ n * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  unfold cycleDist
  generalize (cyc a z).1 = c at *
  obtain rfl | rfl | rfl : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  · omega
  · omega
  · omega

theorem cyc_lift (a b : Fin n) (R : ℕ) (h : cycleDist a b ≤ R) :
    ∃ z : ℤ, -(R : ℤ) ≤ z ∧ z ≤ R ∧ cyc b z = a := by
  have h3 := a.isLt
  have h4 := b.isLt
  unfold cycleDist at h
  rcases Nat.le_total (max a.1 b.1 - min a.1 b.1) (n - (max a.1 b.1 - min a.1 b.1)) with h5 | h5
  · rw [min_eq_left h5] at h
    exact ⟨(a.1 : ℤ) - b.1, by omega, by omega, cyc_eq b a _ 0 (by ring)⟩
  · rw [min_eq_right h5] at h
    rcases Nat.le_total a.1 b.1 with h6 | h6
    · exact ⟨(a.1 : ℤ) - b.1 + n, by omega, by omega, cyc_eq b a _ 1 (by ring)⟩
    · exact ⟨(a.1 : ℤ) - b.1 - n, by omega, by omega, cyc_eq b a _ (-1) (by ring)⟩

end Cycle

/-! ### The lattice cube in the cylinder -/

section CubeInCylinder

theorem siteDist_zero_le {y : Site} {r : ℤ} : siteDist y 0 ≤ r ↔ (-r ≤ y.1 ∧ y.1 ≤ r) ∧
    (-r ≤ y.2.1 ∧ y.2.1 ≤ r) ∧ (-r ≤ y.2.2 ∧ y.2.2 ≤ r) := by
  have h := siteDist_le (x := (0 : Site)) (y := y) (r := r)
  simpa using h

theorem piece_bounds {r : ℕ} (y : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r)) :
    (-(r : ℤ) ≤ y.1.1 ∧ y.1.1 ≤ r) ∧ (-(r : ℤ) ≤ y.1.2.1 ∧ y.1.2.1 ≤ r) ∧
      (-(r : ℤ) ≤ y.1.2.2 ∧ y.1.2.2 ≤ r) :=
  siteDist_zero_le.1 (mem_cubePiece.1 y.2)

/-- The lattice cube of radius `r`, wrapped around the point `w` of the cylinder. -/
def cylEmb {J n r : ℕ} (w : Window J n) (h1 : r + 1 ≤ w.1.1) (h2 : w.1.1 + r + 1 ≤ J)
    (hn : 2 * r + 1 ≤ n) : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r) ↪ Window J n :=
  ⟨fun y => (⟨((w.1.1 : ℤ) + y.1.2.2).toNat, by have := piece_bounds y; omega⟩,
    cyc w.2.1 y.1.1, cyc w.2.2 y.1.2.1), fun y z hyz => by
      have h3 := piece_bounds y
      have h4 := piece_bounds z
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hyz
      obtain ⟨h5, h6, h7⟩ := hyz
      refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact cyc_inj _ h6 (abs_lt.2 ⟨by omega, by omega⟩)
      · exact cyc_inj _ h7 (abs_lt.2 ⟨by omega, by omega⟩)
      · omega⟩

/-- The site `z` is `y + δ`. -/
def Step (δ y z : Site) : Prop := z.1 = y.1 + δ.1 ∧ z.2.1 = y.2.1 + δ.2.1 ∧ z.2.2 = y.2.2 + δ.2.2

instance (δ y z : Site) : Decidable (Step δ y z) :=
  inferInstanceAs (Decidable (z.1 = y.1 + δ.1 ∧ z.2.1 = y.2.1 + δ.2.1 ∧ z.2.2 = y.2.2 + δ.2.2))

/-- A sum over the bonds of one direction in a large model, for two rows that differ only in the interior of
the cube, is a sum over the bonds in the cube. -/
theorem bond_sum {V ι : Type} [Fintype ι] {r : ℕ} (e : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r) ↪ V)
    (a b : ι → V) (ha : Function.Injective a) (hb : Function.Injective b) (δ : Site)
    (hδ : (-1 ≤ δ.1 ∧ δ.1 ≤ 1) ∧ (-1 ≤ δ.2.1 ∧ δ.2.1 ≤ 1) ∧ (-1 ≤ δ.2.2 ∧ δ.2.2 ≤ 1))
    (c : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r) → ι) (hac : ∀ y, a (c y) = e y)
    (hbc : ∀ y z, Step δ y.1 z.1 → b (c y) = e z) (σ τ : Row V)
    (hin : ∀ v, σ v ≠ τ v → ∃ y, siteDist y.1 0 < r ∧ e y = v) :
    ∑ i, (spin (σ (a i)) * spin (σ (b i)) - spin (τ (a i)) * spin (τ (b i))) =
      ∑ q : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r) × ↥(cubeInterior 0 r ∪ cubeBoundary 0 r),
        if Step δ q.1.1 q.2.1 then
          spin (σ (e q.1)) * spin (σ (e q.2)) - spin (τ (e q.1)) * spin (τ (e q.2)) else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_of_injOn (fun q => c q.1) ?_ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
  · intro q hq q' hq' hqq
    have h1 : q.1 = q'.1 := e.injective (by rw [← hac, ← hac]; exact congrArg a hqq)
    have h2 := (Finset.mem_filter.1 hq).2
    have h3 := (Finset.mem_filter.1 hq').2
    refine Prod.ext h1 (Subtype.ext ?_)
    rw [h1] at h2
    exact Prod.ext (h2.1.trans h3.1.symm) (Prod.ext (h2.2.1.trans h3.2.1.symm) (h2.2.2.trans h3.2.2.symm))
  · intro i _ hi
    have h1 : σ (a i) = τ (a i) := by
      by_contra hne
      obtain ⟨y, hy, hyv⟩ := hin _ hne
      have h2 := siteDist_zero_le.1 (show siteDist y.1 0 ≤ (r : ℤ) - 1 by omega)
      refine hi ⟨(y, ⟨(y.1.1 + δ.1, y.1.2.1 + δ.2.1, y.1.2.2 + δ.2.2), mem_cubePiece.2
        (siteDist_zero_le.2 ?_)⟩), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl, rfl⟩),
        ha ((hac y).trans hyv)⟩
      dsimp only
      omega
    have h1' : σ (b i) = τ (b i) := by
      by_contra hne
      obtain ⟨y, hy, hyv⟩ := hin _ hne
      have h2 := siteDist_zero_le.1 (show siteDist y.1 0 ≤ (r : ℤ) - 1 by omega)
      have hmem : ((y.1.1 - δ.1, y.1.2.1 - δ.2.1, y.1.2.2 - δ.2.2) : Site) ∈
          cubeInterior 0 r ∪ cubeBoundary 0 r := by
        refine mem_cubePiece.2 (siteDist_zero_le.2 ?_)
        dsimp only
        omega
      have hst : Step δ (y.1.1 - δ.1, y.1.2.1 - δ.2.1, y.1.2.2 - δ.2.2) y.1 :=
        ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩
      exact hi ⟨(⟨_, hmem⟩, y), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hst⟩),
        hb ((hbc ⟨_, hmem⟩ y hst).trans hyv)⟩
    rw [h1, h1', sub_self]
  · intro q hq
    rw [hac, hbc q.1 q.2 (Finset.mem_filter.1 hq).2]

theorem adj_ind (y z : Site) (u : ℝ) : (if Adj y z then u else 0) =
    ((if Step (1, 0, 0) y z then u else 0) + (if Step (0, 1, 0) y z then u else 0) +
      if Step (0, 0, 1) y z then u else 0) +
    ((if Step (1, 0, 0) z y then u else 0) + (if Step (0, 1, 0) z y then u else 0) +
      if Step (0, 0, 1) z y then u else 0) := by
  have h : Adj y z ↔ Step (1, 0, 0) y z ∨ Step (0, 1, 0) y z ∨ Step (0, 0, 1) y z ∨
      Step (1, 0, 0) z y ∨ Step (0, 1, 0) z y ∨ Step (0, 0, 1) z y := by
    unfold Adj Step
    rcases abs_cases (y.1 - z.1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases (y.2.1 - z.2.1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases abs_cases (y.2.2 - z.2.2) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rw [h1, h2, h3] <;> dsimp only <;> omega
  by_cases h1 : Step (1, 0, 0) y z
  · have h2 : ¬ Step (0, 1, 0) y z := by unfold Step at *; dsimp only at *; omega
    have h3 : ¬ Step (0, 0, 1) y z := by unfold Step at *; dsimp only at *; omega
    have h4 : ¬ Step (1, 0, 0) z y := by unfold Step at *; dsimp only at *; omega
    have h5 : ¬ Step (0, 1, 0) z y := by unfold Step at *; dsimp only at *; omega
    have h6 : ¬ Step (0, 0, 1) z y := by unfold Step at *; dsimp only at *; omega
    simp [h, h1, h2, h3, h4, h5, h6]
  by_cases h2 : Step (0, 1, 0) y z
  · have h3 : ¬ Step (0, 0, 1) y z := by unfold Step at *; dsimp only at *; omega
    have h4 : ¬ Step (1, 0, 0) z y := by unfold Step at *; dsimp only at *; omega
    have h5 : ¬ Step (0, 1, 0) z y := by unfold Step at *; dsimp only at *; omega
    have h6 : ¬ Step (0, 0, 1) z y := by unfold Step at *; dsimp only at *; omega
    simp [h, h1, h2, h3, h4, h5, h6]
  by_cases h3 : Step (0, 0, 1) y z
  · have h4 : ¬ Step (1, 0, 0) z y := by unfold Step at *; dsimp only at *; omega
    have h5 : ¬ Step (0, 1, 0) z y := by unfold Step at *; dsimp only at *; omega
    have h6 : ¬ Step (0, 0, 1) z y := by unfold Step at *; dsimp only at *; omega
    simp [h, h1, h2, h3, h4, h5, h6]
  by_cases h4 : Step (1, 0, 0) z y
  · have h5 : ¬ Step (0, 1, 0) z y := by unfold Step at *; dsimp only at *; omega
    have h6 : ¬ Step (0, 0, 1) z y := by unfold Step at *; dsimp only at *; omega
    simp [h, h1, h2, h3, h4, h5, h6]
  by_cases h5 : Step (0, 1, 0) z y
  · have h6 : ¬ Step (0, 0, 1) z y := by unfold Step at *; dsimp only at *; omega
    simp [h, h1, h2, h3, h4, h5, h6]
  simp [h, h1, h2, h3, h4, h5]

theorem pair_sum (Q : Finset Site) (g : Q → Q → ℝ) (hg : ∀ y z, g y z = g z y) :
    ∑ q : Q × Q, (if Adj q.1.1 q.2.1 then g q.1 q.2 else 0) =
      2 * ((∑ q : Q × Q, if Step (1, 0, 0) q.1.1 q.2.1 then g q.1 q.2 else 0) +
        (∑ q : Q × Q, if Step (0, 1, 0) q.1.1 q.2.1 then g q.1 q.2 else 0) +
        ∑ q : Q × Q, if Step (0, 0, 1) q.1.1 q.2.1 then g q.1 q.2 else 0) := by
  have hswap : ∀ δ : Site, (∑ q : Q × Q, if Step δ q.2.1 q.1.1 then g q.1 q.2 else 0) =
      ∑ q : Q × Q, if Step δ q.1.1 q.2.1 then g q.1 q.2 else 0 := fun δ => by
    rw [← (Equiv.prodComm Q Q).sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hg]
    rfl
  simp only [adj_ind, Finset.sum_add_distrib, hswap]
  ring

/-- The energy of a window without the two vectors at its ends. -/
noncomputable def windowEnergy (n : ℕ) (β : ℝ) (J : ℕ) (σ : Row (Window J n)) : ℝ :=
  ∑ i : Fin J, (rowEnergy n β (rowAt σ i.castSucc) / 2 +
    β * ∑ x : Square n, spin (rowAt σ i.castSucc x) * spin (rowAt σ i.succ x) +
      rowEnergy n β (rowAt σ i.succ) / 2)

theorem window_eq {n : ℕ} {β : ℝ} (P : Perron n β) (J : ℕ) (σ : Row (Window J n)) :
    P.window J σ = P.vec (rowAt σ 0) * P.vec (rowAt σ (Fin.last J)) * P.lam⁻¹ ^ J *
      Real.exp (windowEnergy n β J σ) := by
  unfold Perron.window windowEnergy
  simp only [power_one_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, transfer, Matrix.of_apply, ← Real.exp_sum]
  ring

theorem windowEnergy_eq (n : ℕ) (β : ℝ) (J : ℕ) (σ : Row (Window J n)) :
    windowEnergy n β J σ =
      β * ((∑ v : Window J n, spin (σ v) * spin (σ (v.1, nextOn v.2.1, v.2.2))) +
        (∑ v : Window J n, spin (σ v) * spin (σ (v.1, v.2.1, nextOn v.2.2))) +
        ∑ i : Fin J × Square n, spin (σ (i.1.castSucc, i.2)) * spin (σ (i.1.succ, i.2))) -
      (rowEnergy n β (rowAt σ 0) + rowEnergy n β (rowAt σ (Fin.last J))) / 2 := by
  have h1 := Fin.sum_univ_castSucc fun i : Fin (J + 1) => rowEnergy n β (rowAt σ i)
  have h2 := Fin.sum_univ_succ fun i : Fin (J + 1) => rowEnergy n β (rowAt σ i)
  have h3 : ∑ i : Fin (J + 1), rowEnergy n β (rowAt σ i) =
      β * ((∑ v : Window J n, spin (σ v) * spin (σ (v.1, nextOn v.2.1, v.2.2))) +
        ∑ v : Window J n, spin (σ v) * spin (σ (v.1, v.2.1, nextOn v.2.2))) := by
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.mul_sum]
    rfl
  have h4 : ∑ i : Fin J × Square n, spin (σ (i.1.castSucc, i.2)) * spin (σ (i.1.succ, i.2)) =
      ∑ i : Fin J, ∑ x : Square n, spin (rowAt σ i.castSucc x) * spin (rowAt σ i.succ x) := by
    rw [Fintype.sum_prod_type]
    rfl
  unfold windowEnergy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.mul_sum, h4]
  linarith

/-- The weight of a window factorizes across the boundary of a cube that does not meet its ends. -/
theorem window_dep {n : ℕ} {β : ℝ} (P : Perron n β) {J r : ℕ} (w : Window J n) (h1 : r + 1 ≤ w.1.1)
    (h2 : w.1.1 + r + 1 ≤ J) (hn : 2 * r + 1 ≤ n) :
    DependsOnSites (((Finset.univ.filter fun y : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r) =>
        y.1 ∈ cubeBoundary 0 r)ᶜ).map (cylEmb w h1 h2 hn))ᶜ
      fun σ => P.window J σ /
        isingWeight (fun y z : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r) => if Adj y.1 z.1 then β else 0) 0
          (σ ∘ cylEmb w h1 h2 hn) := by
  intro σ τ hστ
  have hin : ∀ v, σ v ≠ τ v → ∃ y, siteDist y.1 0 < r ∧ cylEmb w h1 h2 hn y = v := by
    intro v hv
    by_contra hno
    refine hv (hστ v (Finset.mem_compl.2 fun hv' => ?_))
    obtain ⟨y, hy, hyv⟩ := Finset.mem_map.1 hv'
    have h3 := mem_cubePiece.1 y.2
    have h4 : ¬ siteDist y.1 0 = r := fun h' =>
      (Finset.mem_compl.1 hy) (Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_cubeBoundary.2 h'⟩)
    exact hno ⟨y, lt_of_le_of_ne h3 h4, hyv⟩
  have hval : ∀ y, ((cylEmb w h1 h2 hn y).1.1 : ℤ) = (w.1.1 : ℤ) + y.1.2.2 := fun y => by
    have := piece_bounds y
    exact Int.toNat_of_nonneg (by omega)
  have hrow : ∀ i : Fin (J + 1), (i.1 = 0 ∨ i.1 = J) → rowAt σ i = rowAt τ i := by
    intro i hi
    funext x
    by_contra hne
    obtain ⟨y, -, hy⟩ := hin (i, x) hne
    have h3 := hval y
    have h4 := piece_bounds y
    rw [hy] at h3
    dsimp only at h3
    omega
  have hr0 := hrow 0 (Or.inl rfl)
  have hrJ := hrow (Fin.last J) (Or.inr rfl)
  let e := cylEmb w h1 h2 hn
  have hvale : ∀ y, ((e y).1.1 : ℤ) = (w.1.1 : ℤ) + y.1.2.2 := hval
  have b1 := bond_sum e (fun v : Window J n => v) (fun v => (v.1, nextOn v.2.1, v.2.2))
    Function.injective_id (fun u v huv => by
      simp only [Prod.mk.injEq] at huv
      exact Prod.ext huv.1 (Prod.ext (nextOn_injective huv.2.1) huv.2.2)) (1, 0, 0) (by norm_num)
    e (fun _ => rfl) (fun y z hyz => by
      obtain ⟨g1, g2, g3⟩ := hyz
      dsimp only at g1 g2 g3
      refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
      · change ((w.1.1 : ℤ) + y.1.2.2).toNat = ((w.1.1 : ℤ) + z.1.2.2).toNat
        rw [g3, add_zero]
      · change nextOn (cyc w.2.1 y.1.1) = cyc w.2.1 z.1.1
        rw [nextOn_cyc, g1]
      · change cyc w.2.2 y.1.2.1 = cyc w.2.2 z.1.2.1
        rw [g2, add_zero]) σ τ hin
  have b2 := bond_sum e (fun v : Window J n => v) (fun v => (v.1, v.2.1, nextOn v.2.2))
    Function.injective_id (fun u v huv => by
      simp only [Prod.mk.injEq] at huv
      exact Prod.ext huv.1 (Prod.ext huv.2.1 (nextOn_injective huv.2.2))) (0, 1, 0) (by norm_num)
    e (fun _ => rfl) (fun y z hyz => by
      obtain ⟨g1, g2, g3⟩ := hyz
      dsimp only at g1 g2 g3
      refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
      · change ((w.1.1 : ℤ) + y.1.2.2).toNat = ((w.1.1 : ℤ) + z.1.2.2).toNat
        rw [g3, add_zero]
      · change cyc w.2.1 y.1.1 = cyc w.2.1 z.1.1
        rw [g1, add_zero]
      · change nextOn (cyc w.2.2 y.1.2.1) = cyc w.2.2 z.1.2.1
        rw [nextOn_cyc, g2]) σ τ hin
  have b3 := bond_sum e (fun i : Fin J × Square n => ((i.1.castSucc, i.2) : Window J n))
    (fun i => (i.1.succ, i.2)) (fun u v huv => by
      simp only [Prod.mk.injEq] at huv
      exact Prod.ext (Fin.castSucc_injective _ huv.1) huv.2) (fun u v huv => by
      simp only [Prod.mk.injEq] at huv
      exact Prod.ext (Fin.succ_injective _ huv.1) huv.2) (0, 0, 1) (by norm_num)
    (fun y => (⟨(e y).1.1, by have := hvale y; have := piece_bounds y; omega⟩, (e y).2)) (fun _ => rfl)
    (fun y z hyz => by
      obtain ⟨g1, g2, g3⟩ := hyz
      dsimp only at g1 g2 g3
      refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
      · have h3 := hvale y
        have h4 := hvale z
        change (e y).1.1 + 1 = (e z).1.1
        omega
      · change cyc w.2.1 y.1.1 = cyc w.2.1 z.1.1
        rw [g1, add_zero]
      · change cyc w.2.2 y.1.2.1 = cyc w.2.2 z.1.2.1
        rw [g2, add_zero]) σ τ hin
  have key := pair_sum (cubeInterior 0 r ∪ cubeBoundary 0 r)
    (fun y z => spin (σ (e y)) * spin (σ (e z)) - spin (τ (e y)) * spin (τ (e z)))
    (fun y z => by ring)
  rw [← b1, ← b2, ← b3] at key
  simp only [Finset.sum_sub_distrib] at key
  have hsub : ∀ q : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r) × ↥(cubeInterior 0 r ∪ cubeBoundary 0 r),
      (if Adj q.1.1 q.2.1 then
        spin (σ (e q.1)) * spin (σ (e q.2)) - spin (τ (e q.1)) * spin (τ (e q.2)) else 0) =
      (if Adj q.1.1 q.2.1 then spin ((σ ∘ e) q.1) * spin ((σ ∘ e) q.2) else 0) -
        if Adj q.1.1 q.2.1 then spin ((τ ∘ e) q.1) * spin ((τ ∘ e) q.2) else 0 := by
    intro q
    split_ifs
    · rfl
    · rw [sub_zero]
  simp only [hsub, Finset.sum_sub_distrib] at key
  change P.window J σ / isingWeight _ 0 (σ ∘ e) = P.window J τ / isingWeight _ 0 (τ ∘ e)
  rw [window_eq, window_eq, pieceWeight_eq, pieceWeight_eq, mul_div_assoc, mul_div_assoc, ← Real.exp_sub,
    ← Real.exp_sub, hr0, hrJ]
  congr 2
  rw [windowEnergy_eq, windowEnergy_eq, hr0, hrJ]
  linear_combination (-β / 2) * key

/-- The shift of a window into the middle of a longer one. -/
def shiftEmb (J M n : ℕ) : Window J n ↪ Window (J + 2 * M) n :=
  ⟨fun x => (⟨x.1.1 + M, by omega⟩, x.2), fun x y h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq, add_left_inj] at h
    exact Prod.ext (Fin.ext h.1) h.2⟩

theorem windowDist_shift {J M n : ℕ} (x y : Window J n) :
    windowDist (shiftEmb J M n x) (shiftEmb J M n y) = windowDist x y := by
  change max (max (x.1.1 + M) (y.1.1 + M) - min (x.1.1 + M) (y.1.1 + M)) (squareDist x.2 y.2) =
    max (max x.1.1 y.1.1 - min x.1.1 y.1.1) (squareDist x.2 y.2)
  congr 1
  omega

theorem windowDist_cylEmb {J n r : ℕ} (w : Window J n) (h1 : r + 1 ≤ w.1.1) (h2 : w.1.1 + r + 1 ≤ J)
    (hn : 2 * r + 1 ≤ n) (y : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r)) :
    windowDist w (cylEmb w h1 h2 hn y) ≤ r := by
  have h := piece_bounds y
  refine max_le ?_ (max_le (cycleDist_cyc _ _ r h.1.1 h.1.2 hn) (cycleDist_cyc _ _ r h.2.1.1 h.2.1.2 hn))
  change max w.1.1 ((w.1.1 : ℤ) + y.1.2.2).toNat - min w.1.1 ((w.1.1 : ℤ) + y.1.2.2).toNat ≤ r
  omega

/-- Two points of one ball of radius `R` differ by a lattice vector of length at most `2 R`. -/
theorem window_lift {J n R : ℕ} (v w c : Window J n) (hv : windowDist v c ≤ R) (hw : windowDist w c ≤ R) :
    ∃ y : Site, siteDist y 0 ≤ 2 * R ∧ (w.1.1 : ℤ) + y.2.2 = v.1.1 ∧ cyc w.2.1 y.1 = v.2.1 ∧
      cyc w.2.2 y.2.1 = v.2.2 := by
  obtain ⟨hv1, hv'⟩ := max_le_iff.1 hv
  obtain ⟨hv2, hv3⟩ := max_le_iff.1 hv'
  obtain ⟨hw1, hw'⟩ := max_le_iff.1 hw
  obtain ⟨hw2, hw3⟩ := max_le_iff.1 hw'
  obtain ⟨z1, a1, a2, a3⟩ := cyc_lift _ _ R hv2
  obtain ⟨z2, b1, b2, b3⟩ := cyc_lift _ _ R hv3
  obtain ⟨z1', c1, c2, c3⟩ := cyc_lift _ _ R hw2
  obtain ⟨z2', d1, d2, d3⟩ := cyc_lift _ _ R hw3
  refine ⟨(z1 - z1', z2 - z2', (v.1.1 : ℤ) - w.1.1), siteDist_zero_le.2 ?_, by ring, cyc_diff a3 c3,
    cyc_diff b3 d3⟩
  dsimp only
  omega

end CubeInCylinder

end PinsAux

open PinsAux

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The windows are consistent: a window of rows is part of a longer one with `M` more rows on both sides. -/
theorem window_extend {n : ℕ} {β : ℝ} (P : Perron n β) (J M : ℕ) (A : Finset (Window J n))
    (η : Row (Window (J + 2 * M) n)) :
    P.windowProb J A (fun x => η (⟨x.1.1 + M, by omega⟩, x.2)) =
      P.windowProb (J + 2 * M) (A.map ⟨fun x => (⟨x.1.1 + M, by omega⟩, x.2), fun x y h => by
        simp only [Prod.mk.injEq, Fin.mk.injEq, add_left_inj] at h
        exact Prod.ext (Fin.ext h.1) h.2⟩) η := by
  unfold Perron.windowProb
  have h := window_restrict P J M (fun σ => if AgreeOn A (fun x => η (⟨x.1.1 + M, by omega⟩, x.2)) σ
    then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff : AgreeOn A (fun x => η (⟨x.1.1 + M, by omega⟩, x.2))
      (fun x => σ (⟨x.1.1 + M, by omega⟩, x.2)) ↔ AgreeOn (A.map ⟨fun x : Window J n =>
        ((⟨x.1.1 + M, by omega⟩, x.2) : Window (J + 2 * M) n), fun x y h => by
          simp only [Prod.mk.injEq, Fin.mk.injEq, add_left_inj] at h
          exact Prod.ext (Fin.ext h.1) h.2⟩) η σ := by
    simp only [AgreeOn, Finset.forall_mem_map]
    exact Iff.rfl
  simp only [hiff]

/-- **Mixing with pinned spins on the cylinder.** -/
theorem pins_cylinder (hExt : ExtremalAssignments) (hCmp : ExteriorComparison T) (ν : ℝ) (hν : 0 < ν)
    (hνm : ν < T.m) :
    ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ (k w : ℕ) (d : ℝ), k₀ ≤ k → d₀ ≤ d → 3 * d ≤ w →
      ∀ P : Perron (S.R k * w) (S.β k), P.Pins (S.R k) d C ν := by
  classical
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h⟩ := free_cube_cross_ratio T hCmp ν hν hνm
  obtain ⟨k₂, hk₂⟩ := scale_pos T hCmp ν hν hνm
  refine ⟨2 * C₁, d₁, max k₁ k₂, by positivity, by linarith, ?_⟩
  intro k w d hk hd hw P J m U V N hUV hUN hVN hcov hfar η
  have hR : 1 ≤ S.R k := hk₂ k ((le_max_right _ _).trans hk)
  have hR' : (1 : ℝ) ≤ S.R k := by exact_mod_cast hR
  have hd4 : 4 ≤ d := hd₁.trans hd
  obtain ⟨r, hr⟩ := exists_radius hR hd4
  obtain ⟨-, hr1, hr2⟩ := radius_bounds hr
  have hRr := two_scale_lt hd4 hr
  have hn : 2 * r + 1 ≤ S.R k * w := by
    have h1 : (2 * r + 1 : ℝ) ≤ S.R k * w := by nlinarith
    exact_mod_cast h1
  generalize hnn : S.R k * w = n at P U V N η hn hcov hfar
  obtain ⟨z, hz⟩ := hcov
  let M := r + 1
  let s := shiftEmb J M n
  let η' : Row (Window (J + 2 * M) n) := fun x =>
    if h : M ≤ x.1.1 ∧ x.1.1 < J + 1 + M then η (⟨x.1.1 - M, by omega⟩, x.2) else true
  have hη : (fun x : Window J n => η' (⟨x.1.1 + M, by omega⟩, x.2)) = η := by
    funext x
    have h1 : M ≤ x.1.1 + M ∧ x.1.1 + M < J + 1 + M := by omega
    change (if h : M ≤ x.1.1 + M ∧ x.1.1 + M < J + 1 + M then
      η (⟨x.1.1 + M - M, by omega⟩, x.2) else true) = η x
    rw [dite_eq_left h1]
    exact congrArg η (Prod.ext (Fin.ext (Nat.add_sub_cancel _ _)) rfl)
  have hprob : ∀ A, P.windowProb J A η = margW (P.window (J + 2 * M)) (A.map s) η' := fun A => by
    have h1 := window_extend P J M A η'
    rw [hη] at h1
    exact h1
  rw [hprob, hprob, hprob, hprob, Finset.map_union, Finset.map_union, Finset.map_union, Finset.map_union]
  have key := cover_bound (P.window (J + 2 * M)) (window_pos P _) m
    (fun i v => windowDist v (s (z i)) ≤ S.R k) (U.map s) (V.map s) (N.map s)
    ((Finset.disjoint_map s).2 hUV) ((Finset.disjoint_map s).2 hUN) ((Finset.disjoint_map s).2 hVN)
    (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨i, hi⟩ := hz u hu
      exact ⟨i, (windowDist_shift u (z i)).le.trans hi⟩)
    (2 * (C₁ * Real.exp (-(ν * d)))) (by positivity) (by
      intro i W N' hW hWU hWz h1 h2 ρ
      obtain ⟨c, hc⟩ := hW
      obtain ⟨u, hu, huc⟩ := Finset.mem_map.1 (hWU hc)
      have hcval : c.1.1 = u.1.1 + (r + 1) := by rw [← huc]; rfl
      have hb1 : r + 1 ≤ c.1.1 := by omega
      have hb2 : c.1.1 + r + 1 ≤ J + 2 * M := by
        have := u.1.isLt
        change c.1.1 + r + 1 ≤ J + 2 * (r + 1)
        omega
      let e := cylEmb c hb1 hb2 hn
      let A : Finset Site := (cubeInterior 0 r ∪ cubeBoundary 0 r).filter fun y =>
        siteDist y 0 ≤ 2 * S.R k ∧ ∃ h : y ∈ cubeInterior 0 r ∪ cubeBoundary 0 r, e ⟨y, h⟩ ∈ W
      have hA : ∀ a ∈ A, siteDist a 0 ≤ 2 * S.R k := fun a ha => (Finset.mem_filter.1 ha).2.1
      have hlift : ∀ v ∈ W, ∃ y : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r), y.1 ∈ A ∧ e y = v := by
        intro v hv
        obtain ⟨y, g1, g2, g3, g4⟩ := window_lift v c _ (hWz v hv) (hWz c hc)
        have hy : y ∈ cubeInterior 0 r ∪ cubeBoundary 0 r := mem_cubePiece.2 (g1.trans (by omega))
        have hev : e ⟨y, hy⟩ = v := by
          refine Prod.ext (Fin.ext ?_) (Prod.ext g3 g4)
          change ((c.1.1 : ℤ) + y.2.2).toNat = v.1.1
          omega
        exact ⟨⟨y, hy⟩, Finset.mem_filter.2 ⟨hy, g1, hy, hev ▸ hv⟩, hev⟩
      have hmap : (Finset.univ.filter fun y : ↥(cubeInterior 0 r ∪ cubeBoundary 0 r) =>
          y.1 ∈ A).map e = W := by
        ext v
        rw [Finset.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact (Finset.mem_filter.1 (Finset.mem_filter.1 hy).2).2.2.2
        · intro hv
          obtain ⟨y, hy, hyv⟩ := hlift v hv
          exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, hyv⟩
      obtain ⟨y₀, hy₀, -⟩ := hlift c hc
      have hcr := h k d ((le_max_left _ _).trans hk) hd 0 r hr A ⟨y₀.1, hy₀⟩ hA
      rw [← hmap] at h1 ⊢
      refine patch_bound hExt e (P.window (J + 2 * M)) (window_pos P _)
        (fun y z => if Adj y.1 z.1 then S.β k else 0) ?_ ?_ _
        (Finset.univ.filter fun y => y.1 ∈ cubeBoundary 0 r) ?_ ?_ ?_ (window_dep P c hb1 hb2 hn) _ N' ?_
        h1 h2 _ hcr ρ
      · intro y z
        have : Adj y.1 z.1 ↔ Adj z.1 y.1 := by
          unfold Adj
          rw [abs_sub_comm y.1.1, abs_sub_comm y.1.2.1, abs_sub_comm y.1.2.2]
        simp only [this]
      · intro y z
        split_ifs
        · exact (S.β_mem k).1.le
        · exact le_rfl
      · exact ⟨y₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy₀⟩⟩
      · have hb : siteDist ((r : ℤ), 0, 0) 0 = r := by simp [siteDist]
        exact ⟨⟨_, mem_cubePiece.2 hb.le⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_cubeBoundary.2 hb⟩⟩
      · rw [Finset.disjoint_left]
        intro y hy hy'
        have h3 := hA y.1 (Finset.mem_filter.1 hy).2
        have h4 := mem_cubeBoundary.1 (Finset.mem_filter.1 hy').2
        omega
      · intro y hy
        obtain ⟨v, hv, hvy⟩ := Finset.mem_map.1 hy
        have h3 := hfar u hu v hv
        have h4 : windowDist c (e y) ≤ r := windowDist_cylEmb c hb1 hb2 hn y
        rw [← hvy, ← huc, windowDist_shift] at h4
        have h5 : (windowDist u v : ℝ) ≤ r := by exact_mod_cast h4
        linarith) η'
  exact key.trans (le_of_eq (by ring))

end

end IsingCompleteness
