-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.BasicPins
public import IsingCompleteness.Proofs.PT.Bulk

/-!
# The Markov property of the rows

Given the row at time zero, the spins at positive times and those at negative times are independent. In a cube this is exact if the shell of the cube is pinned
too, by the Gibbs property; the pins at large distance remove the shell.
-/

@[expose] public section

namespace IsingCompleteness.RowsAux
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter PairTorus

/-! ### One copy, finite sets -/

section finite

/-- `σ` at negative times, and `ξ` elsewhere. -/
def repl (σ ξ : Spins) : Spins := fun x => if x.2.2 < 0 then σ x else ξ x

/-- The two halves are exchanged. -/
lemma cube_exchange {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) (m : ℕ) (ζ ζ' : Spins)
    (h : ∀ x, (x ∉ cube m ∨ x.2.2 = 0) → ζ x = ζ' x) :
    cylProb μ (cube (m + 1)) ζ * cylProb μ (cube (m + 1)) ζ' = cylProb μ (cube (m + 1)) (repl ζ' ζ) * cylProb μ (cube (m + 1)) (repl ζ ζ') := by
  classical
  let I : Finset Site := (cube m).filter fun x => 0 < x.2.2
  have hI : ∀ x ∈ I, x ∈ cube m ∧ 0 < x.2.2 := fun x hx => Finset.mem_filter.1 hx
  have hQ : ∀ x ∈ I, x ∈ cube (m + 1) := fun x hx => cube_mono (Nat.le_succ m) (hI x hx).1
  have hflip : ∀ x ∈ I, ∀ ξ, cylProb μ (cube (m + 1)) (repl ζ' (flipAt x ξ)) = cylProb μ (cube (m + 1)) (repl ζ' ξ) * hfac β ξ x := by
    intro x hx ξ
    have hx0 := (hI x hx).2
    have e1 : repl ζ' (flipAt x ξ) = flipAt x (repl ζ' ξ) := by
      funext y
      by_cases hy : y = x
      · subst hy; simp [repl, flipAt, not_lt.2 hx0.le]
      · simp [repl, flipAt, hy]
    have e2 : hfac β (repl ζ' ξ) x = hfac β ξ x := by
      have h1 : ∀ y : Site, 0 ≤ y.2.2 → repl ζ' ξ y = ξ y := fun y hy => by simp [repl, not_lt.2 hy]
      unfold hfac nb
      rw [h1 x hx0.le]
      congr 4
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [h1 y]
      simp only [nbrs, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only; omega)
    rw [e1, cylProb_flip hμ _ x (hQ x hx) (nbrs_cube (hI x hx).1), e2]
  have key := prop_of_flips (cylProb μ (cube (m + 1))) (fun ξ => cylProb μ (cube (m + 1)) (repl ζ' ξ)) (hfac β) (fun _ _ => Real.exp_pos _) I
    (fun x hx ξ => cylProb_flip hμ _ x (hQ x hx) (nbrs_cube (hI x hx).1) ξ) hflip I (Finset.Subset.refl _) ζ (repl ζ ζ') fun x hx => by
      by_cases h0 : x.2.2 < 0
      · simp [repl, h0]
      · have : repl ζ ζ' x = ζ' x := by simp [repl, h0]
        rw [this]
        refine h x ?_
        by_contra hc
        push Not at hc
        exact hx (Finset.mem_filter.2 ⟨hc.1, lt_of_le_of_ne (not_lt.1 h0) hc.2.symm⟩)
  have e3 : repl ζ' (repl ζ ζ') = ζ' := by funext x; by_cases h0 : x.2.2 < 0 <;> simp [repl, h0]
  rw [e3] at key
  rw [← key, mul_comm]

/-- The pinned part of a cube: its row at time zero and its shell. -/
def wall (m : ℕ) : Finset Site := (cube (m + 1)).filter fun x => x ∉ cube m ∨ x.2.2 = 0

/-- **The Markov property in a cube.** -/
lemma cube_markov {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) (m : ℕ) (U V : Finset Site)
    (hU : ∀ x ∈ U, x ∈ cube m ∧ 0 < x.2.2) (hV : ∀ x ∈ V, x ∈ cube m ∧ x.2.2 < 0) (ζ : Spins) :
    cylProb μ (U ∪ V ∪ wall m) ζ * cylProb μ (wall m) ζ = cylProb μ (U ∪ wall m) ζ * cylProb μ (V ∪ wall m) ζ := by
  classical
  have := hμ.1
  let I : Finset Site := (cube m).filter fun x => x.2.2 ≠ 0
  have hIc : ∀ x ∈ I, x ∈ cube m ∧ x.2.2 ≠ 0 := fun x hx => Finset.mem_filter.1 hx
  have hIQ : I ⊆ cube (m + 1) := fun x hx => cube_mono (Nat.le_succ m) (hIc x hx).1
  have hB : ∀ x ∈ cube (m + 1), x ∉ I → x ∈ wall m := fun x hx hx' => Finset.mem_filter.2 ⟨hx, by
    by_contra hc
    push Not at hc
    exact hx' (Finset.mem_filter.2 ⟨hc.1, hc.2⟩)⟩
  have hBQ : wall m ⊆ cube (m + 1) := Finset.filter_subset _ _
  have hUQ : U ⊆ cube (m + 1) := fun x hx => cube_mono (Nat.le_succ m) (hU x hx).1
  have hVQ : V ⊆ cube (m + 1) := fun x hx => cube_mono (Nat.le_succ m) (hV x hx).1
  have hBI : ∀ x ∈ wall m, x ∉ I := fun x hx hx' => by
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := hIc x hx'
    tauto
  have hUI : ∀ x ∈ U, x ∈ I := fun x hx => Finset.mem_filter.2 ⟨(hU x hx).1, (hU x hx).2.ne'⟩
  have hVI : ∀ x ∈ V, x ∈ I := fun x hx => Finset.mem_filter.2 ⟨(hV x hx).1, (hV x hx).2.ne⟩
  have sp : ∀ A : Finset Site, A ⊆ cube (m + 1) → cylProb μ (A ∪ wall m) ζ =
      ∑ κ : I → Bool, if AgreeOn (A ∪ wall m) ζ (ext I ζ κ) then cylProb μ (cube (m + 1)) (ext I ζ κ) else 0 := fun A hA =>
    cylProb_split μ (Finset.union_subset hA hBQ) (fun x hx hx' => Finset.mem_union_right _ (hB x hx hx')) hIQ ζ
  have s0 := sp ∅ (Finset.empty_subset _)
  rw [Finset.empty_union] at s0
  rw [sp _ (Finset.union_subset hUQ hVQ), s0, sp _ hUQ, sp _ hVQ, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  let sw : (I → Bool) × (I → Bool) → (I → Bool) × (I → Bool) := fun q =>
    (fun x => if x.1.2.2 < 0 then q.2 x else q.1 x, fun x => if x.1.2.2 < 0 then q.1 x else q.2 x)
  have hsw : Function.Involutive sw := fun q => by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> by_cases h0 : x.1.2.2 < 0 <;> simp [sw, h0]
  refine Fintype.sum_equiv hsw.toPerm _ _ fun q => ?_
  have r1 : ext I ζ (sw q).1 = repl (ext I ζ q.2) (ext I ζ q.1) := by
    funext x
    by_cases hx : x ∈ I <;> by_cases h0 : x.2.2 < 0 <;> simp [ext, repl, sw, hx, h0]
  have r2 : ext I ζ (sw q).2 = repl (ext I ζ q.1) (ext I ζ q.2) := by
    funext x
    by_cases hx : x ∈ I <;> by_cases h0 : x.2.2 < 0 <;> simp [ext, repl, sw, hx, h0]
  have hp := cube_exchange hμ m (ext I ζ q.1) (ext I ζ q.2) fun x hx => by
    have : x ∉ I := fun h => by have := hIc x h; tauto
    rw [ext_of_not_mem this, ext_of_not_mem this]
  -- the conditions
  have cB : ∀ κ : I → Bool, AgreeOn (wall m) ζ (ext I ζ κ) := fun κ x hx => (ext_of_not_mem (hBI x hx)).symm
  have cu : ∀ (A : Finset Site) (κ : I → Bool), AgreeOn (A ∪ wall m) ζ (ext I ζ κ) ↔ AgreeOn A ζ (ext I ζ κ) := fun A κ =>
    ⟨fun h x hx => h x (Finset.mem_union_left _ hx), fun h x hx => (Finset.mem_union.1 hx).elim (h x) (cB κ x)⟩
  have c1 : AgreeOn U ζ (ext I ζ (sw q).1) ↔ AgreeOn U ζ (ext I ζ q.1) := by
    refine forall₂_congr fun x hx => ?_
    rw [r1]; simp [repl, not_lt.2 (hU x hx).2.le]
  have c2 : AgreeOn V ζ (ext I ζ (sw q).2) ↔ AgreeOn V ζ (ext I ζ q.1) := by
    refine forall₂_congr fun x hx => ?_
    rw [r2]; simp [repl, (hV x hx).2]
  have c3 : AgreeOn (U ∪ V) ζ (ext I ζ q.1) ↔ AgreeOn U ζ (ext I ζ q.1) ∧ AgreeOn V ζ (ext I ζ q.1) :=
    ⟨fun h => ⟨fun x hx => h x (Finset.mem_union_left _ hx), fun x hx => h x (Finset.mem_union_right _ hx)⟩,
      fun h x hx => (Finset.mem_union.1 hx).elim (h.1 x) (h.2 x)⟩
  change _ = (if AgreeOn (U ∪ wall m) ζ (ext I ζ (sw q).1) then cylProb μ (cube (m + 1)) (ext I ζ (sw q).1) else 0) *
    (if AgreeOn (V ∪ wall m) ζ (ext I ζ (sw q).2) then cylProb μ (cube (m + 1)) (ext I ζ (sw q).2) else 0)
  simp only [cu, c1, c2, c3, cB, if_true]
  rw [r1, r2]
  by_cases a1 : AgreeOn U ζ (ext I ζ q.1) <;> by_cases a2 : AgreeOn V ζ (ext I ζ q.1) <;> simp [a1, a2, hp]

variable {S : ScalingSequence} {k : ℕ}

/-- Spins at a large distance are almost independent of the spins of a finite set, given any other spins. -/
lemma far_pins {C ν d₀ : ℝ} (hν : 0 < ν) (hR : 0 < S.R k) (hB : ∀ d : ℝ, d₀ ≤ d → S.PinsBulk k d C ν) (U₀ : Finset Site) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, U₀ ⊆ cube m₀ ∧ ∀ m, m₀ ≤ m → ∀ U Z N : Finset Site, U ⊆ U₀ → (∀ x ∈ Z, x ∉ cube m) → Disjoint U N → Disjoint Z N → ∀ ζ : Spins,
      |Real.log (cylProb (S.μ k) (U ∪ Z ∪ N) ζ * cylProb (S.μ k) N ζ / (cylProb (S.μ k) (U ∪ N) ζ * cylProb (S.μ k) (Z ∪ N) ζ))| ≤ ε := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, U₀ ⊆ cube (ρ * S.R k) := by
    refine ⟨U₀.sup fun y => (max |y.1| (max |y.2.1| |y.2.2|)).toNat, fun y hy => ?_⟩
    have h0 := Finset.le_sup (f := fun y : Site => (max |y.1| (max |y.2.1| |y.2.2|)).toNat) hy
    have h1 := abs_le.1 (le_max_left |y.1| (max |y.2.1| |y.2.2|))
    have h2 := abs_le.1 ((le_max_left |y.2.1| |y.2.2|).trans (le_max_right |y.1| _))
    have h3 := abs_le.1 ((le_max_right |y.2.1| |y.2.2|).trans (le_max_right |y.1| _))
    have h4 := Nat.le_mul_of_pos_right (U₀.sup fun y : Site => (max |y.1| (max |y.2.1| |y.2.2|)).toNat) hR
    rw [mem_cube]
    omega
  set p : ℝ := (((2 * ρ + 1) ^ 3 : ℕ) : ℝ) with hp
  have hlim : Tendsto (fun d : ℝ => C * p * Real.exp (-(ν * d))) atTop (nhds (C * p * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_id.const_mul_atTop hν
  rw [mul_zero] at hlim
  obtain ⟨D, hD⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  set d : ℕ := ⌈max (max D d₀) 1⌉₊ with hd
  have hd' : max (max D d₀) 1 ≤ d := Nat.le_ceil _
  have hd1 : D ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd'
  have hd2 : d₀ ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hd'
  refine ⟨(ρ + d) * S.R k, hρ.trans (cube_mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))), fun m hm U Z N hU hZ hUN hZN ζ => ?_⟩
  have hUm : U₀ ⊆ cube m := (hρ.trans (cube_mono (Nat.mul_le_mul_right _ (Nat.le_add_right ρ d)))).trans (cube_mono hm)
  have hdisj : Disjoint U Z := Finset.disjoint_left.2 fun x hx hxB => hZ x hxB (hUm (hU hx))
  refine (hB d hd2 ((2 * ρ + 1) ^ 3) U Z N hdisj hUN hZN (cover_cube (S.R k) ρ hR U (hU.trans hρ)) ?_ ζ).trans (hD d hd1).le
  intro x hx y hy
  have a1 := (mem_cube _ x).1 (hρ (hU hx))
  have a2 := mt (mem_cube _ y).2 (hZ y hy)
  have hmz : ((ρ * S.R k : ℕ) : ℤ) + ((d * S.R k : ℕ) : ℤ) ≤ m := by
    have : ρ * S.R k + d * S.R k ≤ m := by rw [← add_mul]; exact hm
    exact_mod_cast this
  have : ((d * S.R k : ℕ) : ℤ) ≤ siteDist x y := by
    unfold siteDist
    generalize ((ρ * S.R k : ℕ) : ℤ) = a at *
    generalize ((d * S.R k : ℕ) : ℤ) = b at *
    rcases (by tauto : ¬ (-(m : ℤ) ≤ y.1 ∧ y.1 ≤ m) ∨ ¬ (-(m : ℤ) ≤ y.2.1 ∧ y.2.1 ≤ m) ∨ ¬ (-(m : ℤ) ≤ y.2.2 ∧ y.2.2 ≤ m)) with g | g | g
    · refine le_trans ?_ (le_max_left _ _)
      rcases abs_cases (x.1 - y.1) with g1 | g1 <;> omega
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      rcases abs_cases (x.2.1 - y.2.1) with g1 | g1 <;> omega
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      rcases abs_cases (x.2.2 - y.2.2) with g1 | g1 <;> omega
  exact_mod_cast this

/-- The row at time zero in the cube of radius `m + 1`. -/
def rowCube (m : ℕ) : Finset Site := (cube (m + 1)).filter fun x => x.2.2 = 0

/-- **The Markov property in the bulk**, for finite sets and a large part of the row. -/
lemma bulk_markov {C ν d₀ : ℝ} (hν : 0 < ν) (hR : 0 < S.R k) (hB : ∀ d : ℝ, d₀ ≤ d → S.PinsBulk k d C ν) (U V : Finset Site)
    (hU : ∀ x ∈ U, 0 < x.2.2) (hV : ∀ x ∈ V, x.2.2 < 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ ζ : Spins,
      |Real.log (cylProb (S.μ k) (U ∪ V ∪ rowCube m) ζ * cylProb (S.μ k) (rowCube m) ζ /
        (cylProb (S.μ k) (U ∪ rowCube m) ζ * cylProb (S.μ k) (V ∪ rowCube m) ζ))| ≤ ε := by
  classical
  obtain ⟨m₀, hm₀, h⟩ := far_pins hν hR hB (U ∪ V) (ε / 3) (by positivity)
  refine ⟨m₀, fun m hm ζ => ?_⟩
  set N := rowCube m with hN
  let Z : Finset Site := (wall m).filter fun x => x.2.2 ≠ 0
  have hNt : ∀ x ∈ N, x.2.2 = 0 := fun x hx => (Finset.mem_filter.1 hx).2
  have hZ : ∀ x ∈ Z, x ∉ cube m := fun x hx => by
    have h1 := Finset.mem_filter.1 hx
    exact (Finset.mem_filter.1 h1.1).2.resolve_right h1.2
  have hZN : Disjoint Z N := Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_filter.1 hx).2 (hNt x hx')
  have hW : Z ∪ N = wall m := by
    ext x
    simp only [Z, hN, rowCube, wall, Finset.mem_union, Finset.mem_filter]
    tauto
  have hUN : Disjoint U N := Finset.disjoint_left.2 fun x hx hx' => (hU x hx).ne' (hNt x hx')
  have hVN : Disjoint V N := Finset.disjoint_left.2 fun x hx hx' => (hV x hx).ne (hNt x hx')
  have hcu : ∀ x ∈ U ∪ V, x ∈ cube m := fun x hx => cube_mono hm (hm₀ hx)
  have h1 := h m hm (U ∪ V) Z N (Finset.Subset.refl _) hZ (Finset.disjoint_union_left.2 ⟨hUN, hVN⟩) hZN ζ
  have h2 := h m hm U Z N Finset.subset_union_left hZ hUN hZN ζ
  have h3 := h m hm V Z N Finset.subset_union_right hZ hVN hZN ζ
  have h4 := cube_markov (S.bulk k) m U V (fun x hx => ⟨hcu x (Finset.mem_union_left _ hx), hU x hx⟩)
    (fun x hx => ⟨hcu x (Finset.mem_union_right _ hx), hV x hx⟩) ζ
  rw [Finset.union_assoc, hW] at h1 h2 h3
  have pos := fun A => cylProb_pos S k A ζ
  have p1 := pos (U ∪ V ∪ wall m); have p2 := pos N; have p3 := pos (U ∪ V ∪ N); have p4 := pos (wall m)
  have p5 := pos (U ∪ wall m); have p6 := pos (U ∪ N); have p7 := pos (V ∪ wall m); have p8 := pos (V ∪ N)
  generalize cylProb (S.μ k) (U ∪ V ∪ wall m) ζ = a1 at *
  generalize cylProb (S.μ k) N ζ = a2 at *
  generalize cylProb (S.μ k) (U ∪ V ∪ N) ζ = a3 at *
  generalize cylProb (S.μ k) (wall m) ζ = a4 at *
  generalize cylProb (S.μ k) (U ∪ wall m) ζ = a5 at *
  generalize cylProb (S.μ k) (U ∪ N) ζ = a6 at *
  generalize cylProb (S.μ k) (V ∪ wall m) ζ = a7 at *
  generalize cylProb (S.μ k) (V ∪ N) ζ = a8 at *
  have hl := congrArg Real.log h4
  rw [Real.log_mul p1.ne' p4.ne', Real.log_mul p5.ne' p7.ne'] at hl
  rw [Real.log_div (mul_pos p1 p2).ne' (mul_pos p3 p4).ne', Real.log_mul p1.ne' p2.ne', Real.log_mul p3.ne' p4.ne'] at h1
  rw [Real.log_div (mul_pos p5 p2).ne' (mul_pos p6 p4).ne', Real.log_mul p5.ne' p2.ne', Real.log_mul p6.ne' p4.ne'] at h2
  rw [Real.log_div (mul_pos p7 p2).ne' (mul_pos p8 p4).ne', Real.log_mul p7.ne' p2.ne', Real.log_mul p8.ne' p4.ne'] at h3
  rw [Real.log_div (mul_pos p3 p2).ne' (mul_pos p6 p8).ne', Real.log_mul p3.ne' p2.ne', Real.log_mul p6.ne' p8.ne']
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end finite

end IsingCompleteness.RowsAux
